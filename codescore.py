import customtkinter as ctk
import tkinter as tk
from tkinter import filedialog, Canvas, messagebox
import ast
import re
import tokenize
import os
import sqlite3
import datetime
import json
import threading
from io import BytesIO
from radon.complexity import cc_visit

# --- CONFIG & THEME ---
ctk.set_appearance_mode("Dark")
ctk.set_default_color_theme("dark-blue")

COLORS = {
    "bg": "#121212",
    "sidebar": "#1E1E1E",
    "panel": "#252526",
    "accent": "#007ACC",  # VS Code Blue
    "success": "#4CAF50",
    "warning": "#FFC107",
    "danger": "#FF5252",
    "text": "#E0E0E0",
    "text_dim": "#858585",
    "chart_line": "#00BCD4",
    "chart_bg": "#2D2D30"
}


# --- 1. VERİTABANI KATMANI (DATABASE MANAGER) ---
class DatabaseManager:
    def __init__(self, db_name="codescore_history.db"):
        self.conn = sqlite3.connect(db_name, check_same_thread=False)
        self.cursor = self.conn.cursor()
        self.create_tables()

    def create_tables(self):
        self.cursor.execute('''
            CREATE TABLE IF NOT EXISTS scans (
                id INTEGER PRIMARY KEY AUTOINCREMENT,
                filename TEXT,
                score INTEGER,
                date TEXT,
                details TEXT
            )
        ''')
        self.conn.commit()

    def save_scan(self, filename, score, details_json):
        date_str = datetime.datetime.now().strftime("%Y-%m-%d %H:%M")
        self.cursor.execute('INSERT INTO scans (filename, score, date, details) VALUES (?, ?, ?, ?)',
                            (filename, score, date_str, details_json))
        self.conn.commit()

    def get_history(self):
        self.cursor.execute('SELECT id, filename, score, date FROM scans ORDER BY id DESC LIMIT 20')
        return self.cursor.fetchall()

    def get_trend_data(self):
        # Grafik için son 10 skoru getir
        self.cursor.execute('SELECT score FROM scans ORDER BY id ASC LIMIT 50')
        data = [row[0] for row in self.cursor.fetchall()]
        return data


# --- 2. AYARLAR YÖNETİCİSİ (CONFIG MANAGER) ---
class ConfigManager:
    def __init__(self):
        self.default_weights = {
            "Karmaşıklık": 20,
            "Satır & Yapı": 15,
            "İsimlendirme": 15,
            "Fonksiyonel": 15,
            "Dokümantasyon": 10,
            "Tip Güvenliği": 10,
            "Güvenlik": 10,
            "Import Temizliği": 5
        }
        self.weights = self.default_weights.copy()

    def update_weight(self, key, value):
        self.weights[key] = int(value)


# --- 3. ANALİZ MOTORU (CORE ENGINE) ---
class CodeAnalyzer:
    def __init__(self, config_manager):
        self.config = config_manager
        self.reset()

    def reset(self):
        self.penalties = {k: 0 for k in self.config.weights}
        self.details = []
        self.raw_code = ""

    def analyze_file(self, file_path):
        self.reset()
        try:
            with open(file_path, 'r', encoding='utf-8') as f:
                self.raw_code = f.read()
                lines = self.raw_code.split('\n')
        except Exception as e:
            return None, f"Dosya Hatası: {str(e)}"

        # Syntax Check
        try:
            tree = ast.parse(self.raw_code)
        except SyntaxError as e:
            self.details.append((e.lineno, "KRİTİK", f"Syntax Hatası: {e.msg}", "danger"))
            return 0, self.penalties

        self._check_lines(lines)
        self._check_ast(tree)
        self._check_complexity()
        self._check_docs(lines)

        total_deduction = sum(self.penalties.values())
        final_score = max(0, 100 - total_deduction)
        return final_score, self.penalties

    def _check_lines(self, lines):
        p = 0
        for i, line in enumerate(lines):
            if len(line) > 120:
                deduct = 2 if len(line) > 150 else 1
                color = "danger" if len(line) > 150 else "warning"
                p += deduct
                self.details.append((i + 1, "Satır", f"Çok uzun satır ({len(line)} krktr).", color))
        self.penalties["Satır & Yapı"] = min(self.config.weights["Satır & Yapı"], p)

    def _check_ast(self, tree):
        # Puan Sayaçları
        counts = {"Fonksiyonel": 0, "İsimlendirme": 0, "Tip Güvenliği": 0, "Güvenlik": 0, "Import Temizliği": 0}

        snake_case = re.compile(r'^[a-z_][a-z0-9_]*$')
        allowed_singles = ['i', 'j', 'k', 'x', 'y', 'z', 'w', 'h', 'r', 'c', 'p', 's', 'e', 'f', 't', 'n', 'm', 'v',
                           '_']

        imported = set()
        used = set()

        for node in ast.walk(tree):
            # Güvenlik
            if isinstance(node, ast.Call) and isinstance(node.func, ast.Name):
                if node.func.id in ['eval', 'exec']:
                    counts["Güvenlik"] += 5
                    self.details.append((node.lineno, "Güvenlik", f"'{node.func.id}' kullanımı çok riskli.", "danger"))

            # Fonksiyon
            if isinstance(node, ast.FunctionDef):
                if not snake_case.match(node.name) and not node.name.startswith("__"):
                    counts["İsimlendirme"] += 1
                    self.details.append((node.lineno, "Stil", f"Fonksiyon '{node.name}' snake_case değil.", "warning"))

                func_len = node.end_lineno - node.lineno
                if func_len > 60:
                    counts["Fonksiyonel"] += 3
                    self.details.append((node.lineno, "Yapı", f"Fonksiyon çok uzun ({func_len} satır).", "danger"))

                if not node.returns:
                    counts["Tip Güvenliği"] += 1
                    self.details.append((node.lineno, "Tip", f"'{node.name}' dönüş tipi yok.", "warning"))

            # Değişken
            elif isinstance(node, ast.Name) and isinstance(node.ctx, ast.Store):
                if node.id.isupper(): continue
                if len(node.id) == 1 and node.id not in allowed_singles:
                    counts["İsimlendirme"] += 1
                    self.details.append((node.lineno, "Stil", f"Anlamsız değişken: '{node.id}'", "warning"))

            # Import
            if isinstance(node, ast.Import):
                for n in node.names: imported.add(n.asname or n.name)
            elif isinstance(node, ast.ImportFrom):
                for n in node.names:
                    if n.name == '*':
                        counts["Import Temizliği"] += 3
                        self.details.append((node.lineno, "Import", "Wildcard import (*) yasak.", "danger"))
                    else:
                        imported.add(n.asname or n.name)
            elif isinstance(node, ast.Name) and isinstance(node.ctx, ast.Load):
                used.add(node.id)

        for imp in imported:
            if imp not in used:
                counts["Import Temizliği"] += 2
                self.details.append((0, "Temizlik", f"Kullanılmayan import: {imp}", "warning"))

        # Cezaları İşle
        for key in counts:
            self.penalties[key] = min(self.config.weights[key], counts[key])

    def _check_complexity(self):
        p = 0
        try:
            for item in cc_visit(self.raw_code):
                if item.complexity > 10:
                    deduct = 3 if item.complexity > 20 else 1
                    p += deduct
                    lvl = "KRİTİK" if item.complexity > 20 else "Yüksek"
                    self.details.append(
                        (item.lineno, "Karmaşıklık", f"{item.name} karmaşıklığı: {item.complexity} ({lvl})",
                         "danger" if lvl == "KRİTİK" else "warning"))
        except:
            pass
        self.penalties["Karmaşıklık"] = min(self.config.weights["Karmaşıklık"], p)

    def _check_docs(self, lines):
        if not lines: return
        comments = sum(1 for line in lines if line.strip().startswith('#'))
        ratio = comments / len(lines)
        p = 0
        if len(lines) > 20 and ratio < 0.05:
            p = 5
            self.details.append((0, "Dokümantasyon", "Kodda neredeyse hiç yorum yok.", "danger"))
        self.penalties["Dokümantasyon"] = min(self.config.weights["Dokümantasyon"], p)


# --- 4. ÖZEL UI BİLEŞENLERİ (CUSTOM WIDGETS) ---

class TrendGraph(ctk.CTkFrame):
    """Geçmiş Skorları Gösteren Çizgi Grafik"""

    def __init__(self, master, width=600, height=200, **kwargs):
        super().__init__(master, fg_color="transparent", **kwargs)
        self.canvas = Canvas(self, width=width, height=height, bg=COLORS["chart_bg"], highlightthickness=0)
        self.canvas.pack(fill="both", expand=True)
        self.width = width
        self.height = height

    def draw(self, data):
        self.canvas.delete("all")
        if not data or len(data) < 2:
            self.canvas.create_text(self.width / 2, self.height / 2, text="Grafik için en az 2 veri gerekli",
                                    fill="white", font=("Arial", 12))
            return

        # Normalize Data
        max_val = 100
        min_val = 0
        x_step = self.width / (len(data) - 1)

        points = []
        for i, score in enumerate(data):
            x = i * x_step
            # Y ekseni ters (0 yukarıda)
            y = self.height - ((score / max_val) * self.height)
            points.append((x, y))

        # Çizgi Çiz
        for i in range(len(points) - 1):
            x1, y1 = points[i]
            x2, y2 = points[i + 1]
            self.canvas.create_line(x1, y1, x2, y2, fill=COLORS["chart_line"], width=3, smooth=True)

            # Nokta koy
            self.canvas.create_oval(x1 - 4, y1 - 4, x1 + 4, y1 + 4, fill="white", outline=COLORS["chart_line"])

        # Son nokta
        lx, ly = points[-1]
        self.canvas.create_oval(lx - 4, ly - 4, lx + 4, ly + 4, fill="white", outline=COLORS["chart_line"])


class RadialGauge(ctk.CTkFrame):
    def __init__(self, master, size=180, **kwargs):
        super().__init__(master, fg_color="transparent", **kwargs)
        self.canvas = Canvas(self, width=size, height=size, bg=COLORS["sidebar"], highlightthickness=0)
        self.canvas.pack()
        self.center = size / 2
        self.radius = size / 2 - 15
        self.score = 0
        self.target = 0
        self.draw_bg()

    def draw_bg(self):
        self.canvas.create_oval(self.center - self.radius, self.center - self.radius,
                                self.center + self.radius, self.center + self.radius,
                                outline="#333", width=15)

    def update_score(self, val):
        self.target = val
        self.animate()

    def animate(self):
        if self.score < self.target:
            self.score += 1
        elif self.score > self.target:
            self.score -= 1

        self.canvas.delete("arc")
        self.canvas.delete("text")

        angle = -(self.score / 100) * 360
        color = COLORS["success"] if self.score >= 80 else COLORS["warning"] if self.score >= 50 else COLORS["danger"]

        # Windows düzeltmesi: capstyle parametresi kaldırıldı.
        self.canvas.create_arc(self.center - self.radius, self.center - self.radius,
                               self.center + self.radius, self.center + self.radius,
                               start=90, extent=angle, style="arc", outline=color, width=15, tags="arc")

        self.canvas.create_text(self.center, self.center, text=str(self.score), font=("Roboto", 40, "bold"),
                                fill="white", tags="text")

        if self.score != self.target:
            self.after(10, self.animate)


class MetricRow(ctk.CTkFrame):
    def __init__(self, master, label, value, **kwargs):
        super().__init__(master, fg_color="transparent", **kwargs)
        ctk.CTkLabel(self, text=label, width=120, anchor="w", font=("Arial", 12)).pack(side="left")
        self.progress = ctk.CTkProgressBar(self, height=8)
        self.progress.pack(side="left", fill="x", expand=True, padx=10)
        self.lbl_val = ctk.CTkLabel(self, text=f"{value}/20", width=40)
        self.lbl_val.pack(side="right")
        self.set_value(value, 20)

    def set_value(self, val, max_val):
        self.progress.set(val / max_val)
        self.lbl_val.configure(text=f"{val}/{max_val}")
        color = COLORS["success"] if (val / max_val) > 0.8 else COLORS["danger"]
        self.progress.configure(progress_color=color)


# --- 5. ANA UYGULAMA (MAIN APPLICATION) ---
class EnterpriseApp(ctk.CTk):
    def __init__(self):
        super().__init__()
        self.title("CodeScore Enterprise Edition")
        self.geometry("1280x850")

        self.db = DatabaseManager()
        self.config = ConfigManager()
        self.analyzer = CodeAnalyzer(self.config)

        self._setup_layout()
        self._setup_sidebar()
        self._setup_tabs()

    def _setup_layout(self):
        self.grid_columnconfigure(1, weight=1)
        self.grid_rowconfigure(0, weight=1)

        self.sidebar = ctk.CTkFrame(self, width=280, corner_radius=0, fg_color=COLORS["sidebar"])
        self.sidebar.grid(row=0, column=0, sticky="nsew")

        self.main_area = ctk.CTkFrame(self, fg_color=COLORS["bg"], corner_radius=0)
        self.main_area.grid(row=0, column=1, sticky="nsew")

    def _setup_sidebar(self):
        # Header
        ctk.CTkLabel(self.sidebar, text="CODESCORE", font=("Montserrat", 28, "bold"), text_color=COLORS["accent"]).pack(
            pady=(40, 5))
        # DÜZELTME: letter_spacing kaldırıldı, manuel boşluk eklendi.
        ctk.CTkLabel(self.sidebar, text="E N T E R P R I S E", font=("Arial", 10), text_color=COLORS["text_dim"]).pack(
            pady=(0, 40))

        # Gauge
        self.gauge = RadialGauge(self.sidebar)
        self.gauge.pack(pady=20)

        # Actions
        self.btn_file = ctk.CTkButton(self.sidebar, text="DOSYA ANALİZİ", height=50, fg_color=COLORS["panel"],
                                      hover_color="#333", border_width=1, border_color="#444",
                                      command=self.analyze_single_file)
        self.btn_file.pack(fill="x", padx=20, pady=10)

        self.btn_folder = ctk.CTkButton(self.sidebar, text="PROJE TARAMA (KLASÖR)", height=50,
                                        fg_color=COLORS["accent"], hover_color="#005fa3", command=self.analyze_folder)
        self.btn_folder.pack(fill="x", padx=20, pady=0)

        # Footer
        ctk.CTkLabel(self.sidebar, text="v4.1.0 Stable", text_color="#555").pack(side="bottom", pady=20)

    def _setup_tabs(self):
        self.tabview = ctk.CTkTabview(self.main_area, fg_color="transparent")
        self.tabview.pack(fill="both", expand=True, padx=20, pady=20)

        self.tab_dash = self.tabview.add("DASHBOARD")
        self.tab_code = self.tabview.add("KOD İNCELEME")
        self.tab_history = self.tabview.add("GEÇMİŞ & TRENDLER")
        self.tab_settings = self.tabview.add("AYARLAR")

        self._build_dashboard()
        self._build_code_viewer()
        self._build_history()
        self._build_settings()

    def _build_dashboard(self):
        # Üst Panel: Metrikler
        self.metrics_frame = ctk.CTkFrame(self.tab_dash, fg_color=COLORS["panel"])
        self.metrics_frame.pack(fill="x", pady=10, ipady=10)

        self.metric_widgets = {}
        idx = 0
        for key, val in self.config.weights.items():
            row = idx // 2
            col = idx % 2
            wid = MetricRow(self.metrics_frame, key, val)
            wid.grid(row=row, column=col, sticky="ew", padx=20, pady=5)
            self.metrics_frame.grid_columnconfigure(col, weight=1)
            self.metric_widgets[key] = wid
            idx += 1

        # Alt Panel: Hatalar
        ctk.CTkLabel(self.tab_dash, text="TESPİT EDİLEN SORUNLAR", font=("Arial", 14, "bold"), anchor="w").pack(
            fill="x", pady=(20, 5))
        self.error_scroll = ctk.CTkScrollableFrame(self.tab_dash, fg_color=COLORS["panel"])
        self.error_scroll.pack(fill="both", expand=True)

    def _build_code_viewer(self):
        self.code_text = ctk.CTkTextbox(self.tab_code, font=("Consolas", 14), fg_color="#1E1E1E", text_color="#D4D4D4",
                                        wrap="none")
        self.code_text.pack(fill="both", expand=True)

    def _build_history(self):
        # Grafik Alanı
        ctk.CTkLabel(self.tab_history, text="KALİTE TREND ANALİZİ", font=("Arial", 14, "bold"), anchor="w").pack(
            fill="x", pady=10)
        self.trend_chart = TrendGraph(self.tab_history, height=250)
        self.trend_chart.pack(fill="x", pady=10)
        self.trend_chart.draw(self.db.get_trend_data())

        # Liste Alanı
        ctk.CTkLabel(self.tab_history, text="SON TARAMALAR", font=("Arial", 14, "bold"), anchor="w").pack(fill="x",
                                                                                                          pady=10)
        self.history_scroll = ctk.CTkScrollableFrame(self.tab_history, fg_color=COLORS["panel"])
        self.history_scroll.pack(fill="both", expand=True)
        self.refresh_history_list()

    def _build_settings(self):
        ctk.CTkLabel(self.tab_settings, text="ANALİZ AĞIRLIK YAPILANDIRMASI", font=("Arial", 16, "bold")).pack(pady=20)

        self.sliders = {}
        for key, val in self.config.weights.items():
            f = ctk.CTkFrame(self.tab_settings, fg_color="transparent")
            f.pack(fill="x", padx=50, pady=10)
            ctk.CTkLabel(f, text=key, width=150, anchor="w").pack(side="left")
            slider = ctk.CTkSlider(f, from_=0, to=40, number_of_steps=40,
                                   command=lambda v, k=key: self.config.update_weight(k, v))
            slider.set(val)
            slider.pack(side="left", fill="x", expand=True)
            self.sliders[key] = slider

    # --- LOGIC ACTIONS ---

    def analyze_single_file(self):
        path = filedialog.askopenfilename(filetypes=[("Python", "*.py")])
        if path:
            self._run_analysis(path)

    def analyze_folder(self):
        folder = filedialog.askdirectory()
        if folder:
            # Basitçe klasördeki tüm .py dosyalarını bul ve ortalamasını al
            files = []
            for root, _, filenames in os.walk(folder):
                for f in filenames:
                    if f.endswith(".py"):
                        files.append(os.path.join(root, f))

            if not files:
                messagebox.showerror("Hata", "Bu klasörde Python dosyası bulunamadı.")
                return

            # Toplu Analiz (Basitleştirilmiş: İlk 10 dosyayı analiz edip ortalama alır)
            total_score = 0
            count = 0
            for f in files[:10]:  # Performans için limit
                score, _ = self.analyzer.analyze_file(f)
                if score is not None:
                    total_score += score
                    count += 1

            avg = int(total_score / count) if count > 0 else 0
            self.gauge.update_score(avg)
            self.db.save_scan(f"Project: {os.path.basename(folder)}", avg, "{}")
            self.refresh_history_list()
            self.trend_chart.draw(self.db.get_trend_data())
            messagebox.showinfo("Tamamlandı", f"Proje Analizi Bitti. Ortalama Skor: {avg}")

    def _run_analysis(self, filepath):
        score, penalties = self.analyzer.analyze_file(filepath)
        if score is None:
            messagebox.showerror("Hata", penalties)
            return

        # 1. UI Güncelle
        self.gauge.update_score(score)

        # 2. Metrik Barlarını Güncelle
        for key, wid in self.metric_widgets.items():
            max_p = self.config.weights[key]
            current = max(0, max_p - penalties.get(key, 0))
            wid.set_value(current, max_p)

        # 3. Hata Listesini Doldur
        for w in self.error_scroll.winfo_children(): w.destroy()

        if not self.analyzer.details:
            ctk.CTkLabel(self.error_scroll, text="🎉 Temiz Kod!", font=("Arial", 18)).pack(pady=20)
        else:
            for line, cat, msg, severity in self.analyzer.details:
                color = COLORS.get(severity, "#fff")
                f = ctk.CTkFrame(self.error_scroll, fg_color="transparent")
                f.pack(fill="x", pady=2, padx=10)
                ctk.CTkLabel(f, text=f"L{line}", width=40, text_color="#888", font=("Consolas", 12)).pack(side="left")
                ctk.CTkFrame(f, width=4, height=20, fg_color=color).pack(side="left", padx=5)
                ctk.CTkLabel(f, text=f"[{cat}] {msg}", anchor="w", text_color="#eee").pack(side="left", fill="x",
                                                                                           expand=True)

        # 4. Kodu Görüntüle ve İşaretle
        self.code_text.delete("0.0", "end")
        self.code_text.insert("0.0", self.analyzer.raw_code)

        for line, cat, msg, severity in self.analyzer.details:
            if line > 0:
                tag = f"err_{line}"
                bg = "#3A1818" if severity == "danger" else "#3A3010"
                self.code_text.tag_add(tag, f"{line}.0", f"{line}.end")
                self.code_text.tag_config(tag, background=bg)

        # 5. DB Kayıt ve Geçmiş Güncelleme
        details_json = json.dumps(self.analyzer.details)
        self.db.save_scan(os.path.basename(filepath), score, details_json)
        self.refresh_history_list()
        self.trend_chart.draw(self.db.get_trend_data())

        # Tabı değiştir
        self.tabview.set("DASHBOARD")

    def refresh_history_list(self):
        for w in self.history_scroll.winfo_children(): w.destroy()
        history = self.db.get_history()
        for row in history:
            hid, fname, score, date = row
            f = ctk.CTkFrame(self.history_scroll, fg_color=COLORS["panel"])
            f.pack(fill="x", pady=2, padx=5)

            c = COLORS["success"] if score > 80 else COLORS["danger"]
            ctk.CTkLabel(f, text=str(score), width=40, text_color=c, font=("Arial", 14, "bold")).pack(side="left",
                                                                                                      padx=10)
            ctk.CTkLabel(f, text=fname, anchor="w").pack(side="left", fill="x", expand=True)
            ctk.CTkLabel(f, text=date, width=120, text_color="#777").pack(side="right", padx=10)


if __name__ == "__main__":
    app = EnterpriseApp()
    app.mainloop()