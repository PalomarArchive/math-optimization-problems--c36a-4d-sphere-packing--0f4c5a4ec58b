module

public import C36aUB.CertBridge


@[expose] public section

namespace SpherePacking4DC36a

open scoped BigOperators


def T1 (α : Type) := α × α
def T2 (α : Type) := T1 α × T1 α
def T3 (α : Type) := T2 α × T2 α
def T4 (α : Type) := T3 α × T3 α
def T5 (α : Type) := T4 α × T4 α

def mkZ1 {α : Type} (z : α) : T1 α := (z, z)
def mkZ2 {α : Type} (z : α) : T2 α := (mkZ1 z, mkZ1 z)
def mkZ3 {α : Type} (z : α) : T3 α := (mkZ2 z, mkZ2 z)
def mkZ4 {α : Type} (z : α) : T4 α := (mkZ3 z, mkZ3 z)
def mkZ5 {α : Type} (z : α) : T5 α := (mkZ4 z, mkZ4 z)

def az1 {α : Type} (p : α → Bool) (t : T1 α) : Bool := p t.1 && p t.2
def az2 {α : Type} (p : α → Bool) (t : T2 α) : Bool := az1 p t.1 && az1 p t.2
def az3 {α : Type} (p : α → Bool) (t : T3 α) : Bool := az2 p t.1 && az2 p t.2
def az4 {α : Type} (p : α → Bool) (t : T4 α) : Bool := az3 p t.1 && az3 p t.2
def az5 {α : Type} (p : α → Bool) (t : T5 α) : Bool := az4 p t.1 && az4 p t.2

def evalT1 {α : Type} (t : T1 α) (ev : ℕ → α → ℝ) : ℝ := ev 0 t.1 + ev 1 t.2
def evalT2 {α : Type} (t : T2 α) (ev : ℕ → α → ℝ) : ℝ := evalT1 t.1 ev + evalT1 t.2 (fun i => ev (i + 2))
def evalT3 {α : Type} (t : T3 α) (ev : ℕ → α → ℝ) : ℝ := evalT2 t.1 ev + evalT2 t.2 (fun i => ev (i + 4))
def evalT4 {α : Type} (t : T4 α) (ev : ℕ → α → ℝ) : ℝ := evalT3 t.1 ev + evalT3 t.2 (fun i => ev (i + 8))
def evalT5 {α : Type} (t : T5 α) (ev : ℕ → α → ℝ) : ℝ := evalT4 t.1 ev + evalT4 t.2 (fun i => ev (i + 16))

private theorem evalT1_mkZ {α : Type} (z : α) (ev : ℕ → α → ℝ) (hz : ∀ i, ev i z = 0) :
    evalT1 (mkZ1 z) ev = 0 := by simp [evalT1, mkZ1, hz]
private theorem evalT2_mkZ {α : Type} (z : α) (ev : ℕ → α → ℝ) (hz : ∀ i, ev i z = 0) :
    evalT2 (mkZ2 z) ev = 0 := by simp [evalT2, mkZ2, evalT1_mkZ, hz]
private theorem evalT3_mkZ {α : Type} (z : α) (ev : ℕ → α → ℝ) (hz : ∀ i, ev i z = 0) :
    evalT3 (mkZ3 z) ev = 0 := by simp [evalT3, mkZ3, evalT2_mkZ, hz]
private theorem evalT4_mkZ {α : Type} (z : α) (ev : ℕ → α → ℝ) (hz : ∀ i, ev i z = 0) :
    evalT4 (mkZ4 z) ev = 0 := by simp [evalT4, mkZ4, evalT3_mkZ, hz]
private theorem evalT5_mkZ {α : Type} (z : α) (ev : ℕ → α → ℝ) (hz : ∀ i, ev i z = 0) :
    evalT5 (mkZ5 z) ev = 0 := by simp [evalT5, mkZ5, evalT4_mkZ, hz]

private theorem evalT1_of_az {α : Type} (p : α → Bool) (t : T1 α) (ev : ℕ → α → ℝ)
    (hp : ∀ i x, p x = true → ev i x = 0) (h : az1 p t = true) : evalT1 t ev = 0 := by
  simp only [az1, Bool.and_eq_true] at h
  simp [evalT1, hp 0 _ h.1, hp 1 _ h.2]
private theorem evalT2_of_az {α : Type} (p : α → Bool) (t : T2 α) (ev : ℕ → α → ℝ)
    (hp : ∀ i x, p x = true → ev i x = 0) (h : az2 p t = true) : evalT2 t ev = 0 := by
  simp only [az2, Bool.and_eq_true] at h
  simp [evalT2, evalT1_of_az p _ _ hp h.1, evalT1_of_az p _ _ (fun i x hx => hp _ x hx) h.2]
private theorem evalT3_of_az {α : Type} (p : α → Bool) (t : T3 α) (ev : ℕ → α → ℝ)
    (hp : ∀ i x, p x = true → ev i x = 0) (h : az3 p t = true) : evalT3 t ev = 0 := by
  simp only [az3, Bool.and_eq_true] at h
  simp [evalT3, evalT2_of_az p _ _ hp h.1, evalT2_of_az p _ _ (fun i x hx => hp _ x hx) h.2]
private theorem evalT4_of_az {α : Type} (p : α → Bool) (t : T4 α) (ev : ℕ → α → ℝ)
    (hp : ∀ i x, p x = true → ev i x = 0) (h : az4 p t = true) : evalT4 t ev = 0 := by
  simp only [az4, Bool.and_eq_true] at h
  simp [evalT4, evalT3_of_az p _ _ hp h.1, evalT3_of_az p _ _ (fun i x hx => hp _ x hx) h.2]
private theorem evalT5_of_az {α : Type} (p : α → Bool) (t : T5 α) (ev : ℕ → α → ℝ)
    (hp : ∀ i x, p x = true → ev i x = 0) (h : az5 p t = true) : evalT5 t ev = 0 := by
  simp only [az5, Bool.and_eq_true] at h
  simp [evalT5, evalT4_of_az p _ _ hp h.1, evalT4_of_az p _ _ (fun i x hx => hp _ x hx) h.2]


def addI1 (d : Int) (i : ℕ) (t : T1 Int) : T1 Int :=
  if i == 0 then (t.1 + d, t.2) else (t.1, t.2 + d)
def addI2 (d : Int) (i : ℕ) (t : T2 Int) : T2 Int :=
  if i < 2 then (addI1 d i t.1, t.2) else (t.1, addI1 d (i - 2) t.2)
def addI3 (d : Int) (i : ℕ) (t : T3 Int) : T3 Int :=
  if i < 4 then (addI2 d i t.1, t.2) else (t.1, addI2 d (i - 4) t.2)
def addI4 (d : Int) (i : ℕ) (t : T4 Int) : T4 Int :=
  if i < 8 then (addI3 d i t.1, t.2) else (t.1, addI3 d (i - 8) t.2)
def addI5 (d : Int) (i : ℕ) (t : T5 Int) : T5 Int :=
  if i < 16 then (addI4 d i t.1, t.2) else (t.1, addI4 d (i - 16) t.2)

def addI4P (d : Int) (ap am : ℕ) (t : T4 Int) : T4 Int :=
  if ap == am then addI4 (2 * d) ap t else addI4 d am (addI4 d ap t)

def addI5P (d : Int) (ap am : ℕ) (t : T5 Int) : T5 Int :=
  if ap == am then addI5 (2 * d) ap t else addI5 d am (addI5 d ap t)

private theorem evalT1_addI1 (d : Int) {i : ℕ} (hi : i < 2) (t : T1 Int) (f : ℕ → ℝ) :
    evalT1 (addI1 d i t) (fun k x => (x : ℝ) * f k) =
      evalT1 t (fun k x => (x : ℝ) * f k) + (d : ℝ) * f i := by
  unfold addI1 evalT1
  by_cases h0 : i = 0
  · subst h0; simp [Int.cast_add]; ring
  · have h1 : i = 1 := by omega
    subst h1; simp [Int.cast_add]; ring

private theorem evalT2_addI2 (d : Int) {i : ℕ} (hi : i < 4) (t : T2 Int) (f : ℕ → ℝ) :
    evalT2 (addI2 d i t) (fun k x => (x : ℝ) * f k) =
      evalT2 t (fun k x => (x : ℝ) * f k) + (d : ℝ) * f i := by
  unfold addI2 evalT2
  by_cases h : i < 2
  · simp only [h, ↓reduceIte, evalT1_addI1 d h]; ring
  · simp only [h, ↓reduceIte, evalT1_addI1 d (show i - 2 < 2 by omega)]
    rw [show i - 2 + 2 = i by omega]; ring

private theorem evalT3_addI3 (d : Int) {i : ℕ} (hi : i < 8) (t : T3 Int) (f : ℕ → ℝ) :
    evalT3 (addI3 d i t) (fun k x => (x : ℝ) * f k) =
      evalT3 t (fun k x => (x : ℝ) * f k) + (d : ℝ) * f i := by
  unfold addI3 evalT3
  by_cases h : i < 4
  · simp only [h, ↓reduceIte, evalT2_addI2 d h]; ring
  · simp only [h, ↓reduceIte, evalT2_addI2 d (show i - 4 < 4 by omega)]
    rw [show i - 4 + 4 = i by omega]; ring

theorem evalT4_addI4 (d : Int) {i : ℕ} (hi : i < 16) (t : T4 Int) (f : ℕ → ℝ) :
    evalT4 (addI4 d i t) (fun k x => (x : ℝ) * f k) =
      evalT4 t (fun k x => (x : ℝ) * f k) + (d : ℝ) * f i := by
  unfold addI4 evalT4
  by_cases h : i < 8
  · simp only [h, ↓reduceIte, evalT3_addI3 d h]; ring
  · simp only [h, ↓reduceIte, evalT3_addI3 d (show i - 8 < 8 by omega)]
    rw [show i - 8 + 8 = i by omega]; ring

theorem evalT5_addI5 (d : Int) {i : ℕ} (hi : i < 32) (t : T5 Int) (f : ℕ → ℝ) :
    evalT5 (addI5 d i t) (fun k x => (x : ℝ) * f k) =
      evalT5 t (fun k x => (x : ℝ) * f k) + (d : ℝ) * f i := by
  unfold addI5 evalT5
  by_cases h : i < 16
  · simp only [h, ↓reduceIte, evalT4_addI4 d h]; ring
  · simp only [h, ↓reduceIte, evalT4_addI4 d (show i - 16 < 16 by omega)]
    rw [show i - 16 + 16 = i by omega]; ring

theorem evalT4_addI4P (d : Int) {ap am : ℕ} (hp : ap < 16) (hm : am < 16) (t : T4 Int) (f : ℕ → ℝ) :
    evalT4 (addI4P d ap am t) (fun k x => (x : ℝ) * f k) =
      evalT4 t (fun k x => (x : ℝ) * f k) + (d : ℝ) * (f ap + f am) := by
  unfold addI4P
  by_cases h : ap = am
  · subst h; simp only [beq_self_eq_true, ↓reduceIte, evalT4_addI4 (2 * d) hp, Int.cast_mul, Int.cast_ofNat]; ring
  · have hb : (ap == am) = false := beq_false_of_ne h
    simp only [hb, Bool.false_eq_true, ↓reduceIte, evalT4_addI4 d hm, evalT4_addI4 d hp]; ring

theorem evalT5_addI5P (d : Int) {ap am : ℕ} (hp : ap < 32) (hm : am < 32) (t : T5 Int) (f : ℕ → ℝ) :
    evalT5 (addI5P d ap am t) (fun k x => (x : ℝ) * f k) =
      evalT5 t (fun k x => (x : ℝ) * f k) + (d : ℝ) * (f ap + f am) := by
  unfold addI5P
  by_cases h : ap = am
  · subst h; simp only [beq_self_eq_true, ↓reduceIte, evalT5_addI5 (2 * d) hp, Int.cast_mul, Int.cast_ofNat]; ring
  · have hb : (ap == am) = false := beq_false_of_ne h
    simp only [hb, Bool.false_eq_true, ↓reduceIte, evalT5_addI5 d hm, evalT5_addI5 d hp]; ring


abbrev Grid13 := T5 (T4 (T4 Int))
abbrev Grid15 := T5 (T5 (T5 Int))

def grid13Zero : Grid13 := mkZ5 (mkZ4 (mkZ4 (0 : Int)))
def grid15Zero : Grid15 := mkZ5 (mkZ5 (mkZ5 (0 : Int)))

def grid13AllZero (g : Grid13) : Bool := az5 (az4 (az4 (fun x => x == 0))) g
def grid15AllZero (g : Grid15) : Bool := az5 (az5 (az5 (fun x => x == 0))) g

def evalGrid13 (g : Grid13) (u v t : ℝ) : ℝ :=
  evalT5 g (fun c tb =>
    evalT4 tb (fun b ta =>
      evalT4 ta (fun a x => (x : ℝ) * (chebT a u * chebT b v * chebT c t))))

def evalGrid15 (g : Grid15) (u v t : ℝ) : ℝ :=
  evalT5 g (fun c tb =>
    evalT5 tb (fun b ta =>
      evalT5 ta (fun a x => (x : ℝ) * (chebT a u * chebT b v * chebT c t))))

theorem evalGrid13_zero (u v t : ℝ) : evalGrid13 grid13Zero u v t = 0 := by
  unfold evalGrid13 grid13Zero
  exact evalT5_mkZ _ _ (fun c => evalT4_mkZ _ _ (fun b => evalT4_mkZ _ _ (fun a => by simp)))

theorem evalGrid15_zero (u v t : ℝ) : evalGrid15 grid15Zero u v t = 0 := by
  unfold evalGrid15 grid15Zero
  exact evalT5_mkZ _ _ (fun c => evalT5_mkZ _ _ (fun b => evalT5_mkZ _ _ (fun a => by simp)))

theorem evalGrid13_eq_zero_of_allZero (g : Grid13) (h : grid13AllZero g = true) (u v t : ℝ) :
    evalGrid13 g u v t = 0 := by
  unfold evalGrid13
  exact evalT5_of_az _ g _ (fun c tb htb =>
    evalT4_of_az _ tb _ (fun b ta hta =>
      evalT4_of_az _ ta _ (fun a x hx => by
        simp only [beq_iff_eq] at hx; simp [hx]) hta) htb) h

theorem evalGrid15_eq_zero_of_allZero (g : Grid15) (h : grid15AllZero g = true) (u v t : ℝ) :
    evalGrid15 g u v t = 0 := by
  unfold evalGrid15
  exact evalT5_of_az _ g _ (fun c tb htb =>
    evalT5_of_az _ tb _ (fun b ta hta =>
      evalT5_of_az _ ta _ (fun a x hx => by
        simp only [beq_iff_eq] at hx; simp [hx]) hta) htb) h


def upd1 {α : Type} (f : α → α) (i : ℕ) (t : T1 α) : T1 α :=
  if i == 0 then (f t.1, t.2) else (t.1, f t.2)
def upd2 {α : Type} (f : α → α) (i : ℕ) (t : T2 α) : T2 α :=
  if i < 2 then (upd1 f i t.1, t.2) else (t.1, upd1 f (i - 2) t.2)
def upd3 {α : Type} (f : α → α) (i : ℕ) (t : T3 α) : T3 α :=
  if i < 4 then (upd2 f i t.1, t.2) else (t.1, upd2 f (i - 4) t.2)
def upd4 {α : Type} (f : α → α) (i : ℕ) (t : T4 α) : T4 α :=
  if i < 8 then (upd3 f i t.1, t.2) else (t.1, upd3 f (i - 8) t.2)
def upd5 {α : Type} (f : α → α) (i : ℕ) (t : T5 α) : T5 α :=
  if i < 16 then (upd4 f i t.1, t.2) else (t.1, upd4 f (i - 16) t.2)

private theorem evalT1_upd {α : Type} (f : α → α) {i : ℕ} (hi : i < 2) (t : T1 α)
    (ev : ℕ → α → ℝ) (delta : ℝ) (hf : ∀ x, ev i (f x) = ev i x + delta) :
    evalT1 (upd1 f i t) ev = evalT1 t ev + delta := by
  unfold upd1 evalT1
  by_cases h0 : i = 0
  · subst h0; simp [hf]; ring
  · have h1 : i = 1 := by omega
    subst h1; simp [hf]; ring

private theorem evalT2_upd {α : Type} (f : α → α) {i : ℕ} (hi : i < 4) (t : T2 α)
    (ev : ℕ → α → ℝ) (delta : ℝ) (hf : ∀ x, ev i (f x) = ev i x + delta) :
    evalT2 (upd2 f i t) ev = evalT2 t ev + delta := by
  unfold upd2 evalT2
  by_cases h : i < 2
  · simp only [h, ↓reduceIte, evalT1_upd f h t.1 ev delta hf]; ring
  · simp only [h, ↓reduceIte]
    have h1 := evalT1_upd f (show i - 2 < 2 by omega) t.2 (fun k => ev (k + 2)) delta
      (fun x => by rw [show i - 2 + 2 = i by omega]; exact hf x)
    rw [h1]; ring

private theorem evalT3_upd {α : Type} (f : α → α) {i : ℕ} (hi : i < 8) (t : T3 α)
    (ev : ℕ → α → ℝ) (delta : ℝ) (hf : ∀ x, ev i (f x) = ev i x + delta) :
    evalT3 (upd3 f i t) ev = evalT3 t ev + delta := by
  unfold upd3 evalT3
  by_cases h : i < 4
  · simp only [h, ↓reduceIte, evalT2_upd f h t.1 ev delta hf]; ring
  · simp only [h, ↓reduceIte]
    have h1 := evalT2_upd f (show i - 4 < 4 by omega) t.2 (fun k => ev (k + 4)) delta
      (fun x => by rw [show i - 4 + 4 = i by omega]; exact hf x)
    rw [h1]; ring

theorem evalT4_upd {α : Type} (f : α → α) {i : ℕ} (hi : i < 16) (t : T4 α)
    (ev : ℕ → α → ℝ) (delta : ℝ) (hf : ∀ x, ev i (f x) = ev i x + delta) :
    evalT4 (upd4 f i t) ev = evalT4 t ev + delta := by
  unfold upd4 evalT4
  by_cases h : i < 8
  · simp only [h, ↓reduceIte, evalT3_upd f h t.1 ev delta hf]; ring
  · simp only [h, ↓reduceIte]
    have h1 := evalT3_upd f (show i - 8 < 8 by omega) t.2 (fun k => ev (k + 8)) delta
      (fun x => by rw [show i - 8 + 8 = i by omega]; exact hf x)
    rw [h1]; ring

theorem evalT5_upd {α : Type} (f : α → α) {i : ℕ} (hi : i < 32) (t : T5 α)
    (ev : ℕ → α → ℝ) (delta : ℝ) (hf : ∀ x, ev i (f x) = ev i x + delta) :
    evalT5 (upd5 f i t) ev = evalT5 t ev + delta := by
  unfold upd5 evalT5
  by_cases h : i < 16
  · simp only [h, ↓reduceIte, evalT4_upd f h t.1 ev delta hf]; ring
  · simp only [h, ↓reduceIte]
    have h1 := evalT4_upd f (show i - 16 < 16 by omega) t.2 (fun k => ev (k + 16)) delta
      (fun x => by rw [show i - 16 + 16 = i by omega]; exact hf x)
    rw [h1]; ring


def addG13B4P (d : Int) (ap am bp bm : ℕ) (tb : T4 (T4 Int)) : T4 (T4 Int) :=
  if bp == bm then upd4 (addI4P (2 * d) ap am) bp tb
  else upd4 (addI4P d ap am) bm (upd4 (addI4P d ap am) bp tb)

def addG13Prod8 (g : Grid13) (a1 b1 c1 a2 b2 c2 : ℕ) (val : Int) : Grid13 :=
  let ap := a1 + a2; let am := natAbsDiff a1 a2
  let bp := b1 + b2; let bm := natAbsDiff b1 b2
  let cp := c1 + c2; let cm := natAbsDiff c1 c2
  if cp == cm then upd5 (addG13B4P (2 * val) ap am bp bm) cp g
  else upd5 (addG13B4P val ap am bp bm) cm (upd5 (addG13B4P val ap am bp bm) cp g)

def addG15B5P (d : Int) (ap am bp bm : ℕ) (tb : T5 (T5 Int)) : T5 (T5 Int) :=
  if bp == bm then upd5 (addI5P (2 * d) ap am) bp tb
  else upd5 (addI5P d ap am) bm (upd5 (addI5P d ap am) bp tb)

def addG15Prod8 (g : Grid15) (a1 b1 c1 a2 b2 c2 : ℕ) (val : Int) : Grid15 :=
  let ap := a1 + a2; let am := natAbsDiff a1 a2
  let bp := b1 + b2; let bm := natAbsDiff b1 b2
  let cp := c1 + c2; let cm := natAbsDiff c1 c2
  if cp == cm then upd5 (addG15B5P (2 * val) ap am bp bm) cp g
  else upd5 (addG15B5P val ap am bp bm) cm (upd5 (addG15B5P val ap am bp bm) cp g)

theorem evalGrid13_addProd8 (g : Grid13) {a1 b1 c1 a2 b2 c2 : ℕ}
    (ha : a1 + a2 < 16) (hb : b1 + b2 < 16) (hc : c1 + c2 < 32)
    (val : Int) (u v t : ℝ) :
    evalGrid13 (addG13Prod8 g a1 b1 c1 a2 b2 c2 val) u v t =
      evalGrid13 g u v t +
        8 * (val : ℝ) * (chebT a1 u * chebT b1 v * chebT c1 t) *
          (chebT a2 u * chebT b2 v * chebT c2 t) := by
  have ham : natAbsDiff a1 a2 < 16 := by unfold natAbsDiff; split_ifs <;> omega
  have hbm : natAbsDiff b1 b2 < 16 := by unfold natAbsDiff; split_ifs <;> omega
  have hcm : natAbsDiff c1 c2 < 32 := by unfold natAbsDiff; split_ifs <;> omega
  have hB : ∀ (d : Int) (c : ℕ) (tb : T4 (T4 Int)),
      evalT4 (addG13B4P d (a1 + a2) (natAbsDiff a1 a2) (b1 + b2) (natAbsDiff b1 b2) tb)
        (fun b ta => evalT4 ta (fun a x => (x : ℝ) * (chebT a u * chebT b v * chebT c t))) =
      evalT4 tb (fun b ta => evalT4 ta (fun a x => (x : ℝ) * (chebT a u * chebT b v * chebT c t))) +
        (d : ℝ) * (chebT (a1 + a2) u + chebT (natAbsDiff a1 a2) u) *
          (chebT (b1 + b2) v + chebT (natAbsDiff b1 b2) v) * chebT c t := by
    intro d c tb
    have hA : ∀ (d' : Int) (b : ℕ) (ta : T4 Int),
        evalT4 (addI4P d' (a1 + a2) (natAbsDiff a1 a2) ta)
          (fun a x => (x : ℝ) * (chebT a u * chebT b v * chebT c t)) =
        evalT4 ta (fun a x => (x : ℝ) * (chebT a u * chebT b v * chebT c t)) +
          (d' : ℝ) * (chebT (a1 + a2) u + chebT (natAbsDiff a1 a2) u) * chebT b v * chebT c t := by
      intro d' b ta
      rw [evalT4_addI4P d' ha ham ta (fun a => chebT a u * chebT b v * chebT c t)]; ring
    unfold addG13B4P
    by_cases hbeq : b1 + b2 = natAbsDiff b1 b2
    · rw [hbeq]; simp only [beq_self_eq_true, ↓reduceIte]
      rw [evalT4_upd _ hbm tb _ _ (fun ta => hA (2 * d) (natAbsDiff b1 b2) ta),
          Int.cast_mul, Int.cast_ofNat]; ring
    · have hbf : ((b1 + b2) == natAbsDiff b1 b2) = false := beq_false_of_ne hbeq
      simp only [hbf, Bool.false_eq_true, ↓reduceIte]
      rw [evalT4_upd _ hbm _ _ _ (fun ta => hA d (natAbsDiff b1 b2) ta),
          evalT4_upd _ hb _ _ _ (fun ta => hA d (b1 + b2) ta)]; ring
  unfold evalGrid13 addG13Prod8; dsimp only
  have hprod :
      (chebT (a1 + a2) u + chebT (natAbsDiff a1 a2) u) *
      (chebT (b1 + b2) v + chebT (natAbsDiff b1 b2) v) *
      (chebT (c1 + c2) t + chebT (natAbsDiff c1 c2) t) =
      8 * (chebT a1 u * chebT b1 v * chebT c1 t) * (chebT a2 u * chebT b2 v * chebT c2 t) := by
    rw [← two_mul_chebT_mul_natAbsDiff a1 a2 u, ← two_mul_chebT_mul_natAbsDiff b1 b2 v,
        ← two_mul_chebT_mul_natAbsDiff c1 c2 t]; ring
  by_cases hceq : c1 + c2 = natAbsDiff c1 c2
  · rw [hceq]; simp only [beq_self_eq_true, ↓reduceIte]
    rw [evalT5_upd _ hcm g _ _ (fun tb => hB (2 * val) (natAbsDiff c1 c2) tb),
        Int.cast_mul, Int.cast_ofNat]
    rw [hceq] at hprod; linear_combination (val : ℝ) * hprod
  · have hcf : ((c1 + c2) == natAbsDiff c1 c2) = false := beq_false_of_ne hceq
    simp only [hcf, Bool.false_eq_true, ↓reduceIte]
    rw [evalT5_upd _ hcm _ _ _ (fun tb => hB val (natAbsDiff c1 c2) tb),
        evalT5_upd _ hc _ _ _ (fun tb => hB val (c1 + c2) tb)]
    linear_combination (val : ℝ) * hprod

theorem evalGrid15_addProd8 (g : Grid15) {a1 b1 c1 a2 b2 c2 : ℕ}
    (ha : a1 + a2 < 32) (hb : b1 + b2 < 32) (hc : c1 + c2 < 32)
    (val : Int) (u v t : ℝ) :
    evalGrid15 (addG15Prod8 g a1 b1 c1 a2 b2 c2 val) u v t =
      evalGrid15 g u v t +
        8 * (val : ℝ) * (chebT a1 u * chebT b1 v * chebT c1 t) *
          (chebT a2 u * chebT b2 v * chebT c2 t) := by
  have ham : natAbsDiff a1 a2 < 32 := by unfold natAbsDiff; split_ifs <;> omega
  have hbm : natAbsDiff b1 b2 < 32 := by unfold natAbsDiff; split_ifs <;> omega
  have hcm : natAbsDiff c1 c2 < 32 := by unfold natAbsDiff; split_ifs <;> omega
  have hB : ∀ (d : Int) (c : ℕ) (tb : T5 (T5 Int)),
      evalT5 (addG15B5P d (a1 + a2) (natAbsDiff a1 a2) (b1 + b2) (natAbsDiff b1 b2) tb)
        (fun b ta => evalT5 ta (fun a x => (x : ℝ) * (chebT a u * chebT b v * chebT c t))) =
      evalT5 tb (fun b ta => evalT5 ta (fun a x => (x : ℝ) * (chebT a u * chebT b v * chebT c t))) +
        (d : ℝ) * (chebT (a1 + a2) u + chebT (natAbsDiff a1 a2) u) *
          (chebT (b1 + b2) v + chebT (natAbsDiff b1 b2) v) * chebT c t := by
    intro d c tb
    have hA : ∀ (d' : Int) (b : ℕ) (ta : T5 Int),
        evalT5 (addI5P d' (a1 + a2) (natAbsDiff a1 a2) ta)
          (fun a x => (x : ℝ) * (chebT a u * chebT b v * chebT c t)) =
        evalT5 ta (fun a x => (x : ℝ) * (chebT a u * chebT b v * chebT c t)) +
          (d' : ℝ) * (chebT (a1 + a2) u + chebT (natAbsDiff a1 a2) u) * chebT b v * chebT c t := by
      intro d' b ta
      rw [evalT5_addI5P d' ha ham ta (fun a => chebT a u * chebT b v * chebT c t)]; ring
    unfold addG15B5P
    by_cases hbeq : b1 + b2 = natAbsDiff b1 b2
    · rw [hbeq]; simp only [beq_self_eq_true, ↓reduceIte]
      rw [evalT5_upd _ hbm tb _ _ (fun ta => hA (2 * d) (natAbsDiff b1 b2) ta),
          Int.cast_mul, Int.cast_ofNat]; ring
    · have hbf : ((b1 + b2) == natAbsDiff b1 b2) = false := beq_false_of_ne hbeq
      simp only [hbf, Bool.false_eq_true, ↓reduceIte]
      rw [evalT5_upd _ hbm _ _ _ (fun ta => hA d (natAbsDiff b1 b2) ta),
          evalT5_upd _ hb _ _ _ (fun ta => hA d (b1 + b2) ta)]; ring
  unfold evalGrid15 addG15Prod8; dsimp only
  have hprod :
      (chebT (a1 + a2) u + chebT (natAbsDiff a1 a2) u) *
      (chebT (b1 + b2) v + chebT (natAbsDiff b1 b2) v) *
      (chebT (c1 + c2) t + chebT (natAbsDiff c1 c2) t) =
      8 * (chebT a1 u * chebT b1 v * chebT c1 t) * (chebT a2 u * chebT b2 v * chebT c2 t) := by
    rw [← two_mul_chebT_mul_natAbsDiff a1 a2 u, ← two_mul_chebT_mul_natAbsDiff b1 b2 v,
        ← two_mul_chebT_mul_natAbsDiff c1 c2 t]; ring
  by_cases hceq : c1 + c2 = natAbsDiff c1 c2
  · rw [hceq]; simp only [beq_self_eq_true, ↓reduceIte]
    rw [evalT5_upd _ hcm g _ _ (fun tb => hB (2 * val) (natAbsDiff c1 c2) tb),
        Int.cast_mul, Int.cast_ofNat]
    rw [hceq] at hprod; linear_combination (val : ℝ) * hprod
  · have hcf : ((c1 + c2) == natAbsDiff c1 c2) = false := beq_false_of_ne hceq
    simp only [hcf, Bool.false_eq_true, ↓reduceIte]
    rw [evalT5_upd _ hcm _ _ _ (fun tb => hB val (natAbsDiff c1 c2) tb),
        evalT5_upd _ hc _ _ _ (fun tb => hB val (c1 + c2) tb)]
    linear_combination (val : ℝ) * hprod


def addG13Scaled (g : Grid13) (p : List (ℕ × ℕ × ℕ × Int)) (scale : Int) : Grid13 :=
  match p with
  | [] => g
  | (a, b, c, v) :: rest =>
      addG13Scaled (upd5 (upd4 (addI4 (scale * v) a) b) c g) rest scale

def addG15Scaled (g : Grid15) (p : List (ℕ × ℕ × ℕ × Int)) (scale : Int) : Grid15 :=
  match p with
  | [] => g
  | (a, b, c, v) :: rest =>
      addG15Scaled (upd5 (upd5 (addI5 (scale * v) a) b) c g) rest scale

def checkListDeg13 (p : List (ℕ × ℕ × ℕ × Int)) : Bool :=
  p.all (fun x => decide (x.1 < 16 ∧ x.2.1 < 16 ∧ x.2.2.1 < 32))

theorem listDeg13_of_check (p : List (ℕ × ℕ × ℕ × Int)) (h : checkListDeg13 p = true) :
    ∀ x ∈ p, x.1 < 16 ∧ x.2.1 < 16 ∧ x.2.2.1 < 32 := by
  unfold checkListDeg13 at h
  rw [List.all_eq_true] at h
  intro x hx; exact of_decide_eq_true (h x hx)

theorem evalGrid13_addScaled (g : Grid13) (p : List (ℕ × ℕ × ℕ × Int))
    (hp : ∀ x ∈ p, x.1 < 16 ∧ x.2.1 < 16 ∧ x.2.2.1 < 32) (scale : Int) (u v t : ℝ) :
    evalGrid13 (addG13Scaled g p scale) u v t =
      evalGrid13 g u v t + (scale : ℝ) * evalCheb3List p u v t := by
  induction p generalizing g with
  | nil => simp [addG13Scaled, evalCheb3List]
  | cons hd rest ih =>
    rcases hd with ⟨a, b, c, val⟩
    have hhd := hp (a, b, c, val) List.mem_cons_self
    have hrest : ∀ x ∈ rest, x.1 < 16 ∧ x.2.1 < 16 ∧ x.2.2.1 < 32 :=
      fun x hx => hp x (List.mem_cons_of_mem _ hx)
    simp only [addG13Scaled, evalCheb3List]
    rw [ih _ hrest]
    have hstep : evalGrid13 (upd5 (upd4 (addI4 (scale * val) a) b) c g) u v t =
        evalGrid13 g u v t + ((scale * val : Int) : ℝ) * (chebT a u * chebT b v * chebT c t) := by
      unfold evalGrid13
      exact evalT5_upd _ hhd.2.2 g _ _ (fun tb =>
        evalT4_upd _ hhd.2.1 tb _ _ (fun ta =>
          evalT4_addI4 (scale * val) hhd.1 ta (fun a' => chebT a' u * chebT b v * chebT c t)))
    rw [hstep, Int.cast_mul]; ring

theorem evalGrid15_addScaled (g : Grid15) (p : List (ℕ × ℕ × ℕ × Int))
    (hp : ∀ x ∈ p, x.1 < 32 ∧ x.2.1 < 32 ∧ x.2.2.1 < 32) (scale : Int) (u v t : ℝ) :
    evalGrid15 (addG15Scaled g p scale) u v t =
      evalGrid15 g u v t + (scale : ℝ) * evalCheb3List p u v t := by
  induction p generalizing g with
  | nil => simp [addG15Scaled, evalCheb3List]
  | cons hd rest ih =>
    rcases hd with ⟨a, b, c, val⟩
    have hhd := hp (a, b, c, val) List.mem_cons_self
    have hrest : ∀ x ∈ rest, x.1 < 32 ∧ x.2.1 < 32 ∧ x.2.2.1 < 32 :=
      fun x hx => hp x (List.mem_cons_of_mem _ hx)
    simp only [addG15Scaled, evalCheb3List]
    rw [ih _ hrest]
    have hstep : evalGrid15 (upd5 (upd5 (addI5 (scale * val) a) b) c g) u v t =
        evalGrid15 g u v t + ((scale * val : Int) : ℝ) * (chebT a u * chebT b v * chebT c t) := by
      unfold evalGrid15
      exact evalT5_upd _ hhd.2.2 g _ _ (fun tb =>
        evalT5_upd _ hhd.2.1 tb _ _ (fun ta =>
          evalT5_addI5 (scale * val) hhd.1 ta (fun a' => chebT a' u * chebT b v * chebT c t)))
    rw [hstep, Int.cast_mul]; ring

def evalUpperRow (r_i : List (ℕ × ℕ × ℕ × Int)) (first : Bool) :
    List Int → List (List (ℕ × ℕ × ℕ × Int)) → ℝ → ℝ → ℝ → ℝ
  | q_ij :: qr, b_j :: br, u, v, t =>
      (if first then (q_ij : ℝ) else 2 * (q_ij : ℝ)) *
        evalCheb3List r_i u v t * evalCheb3List b_j u v t +
      evalUpperRow r_i false qr br u v t
  | _, _, _, _, _ => 0

def evalUpperForm :
    List (List Int) → List (List (ℕ × ℕ × ℕ × Int)) → List (List (ℕ × ℕ × ℕ × Int)) → ℝ → ℝ → ℝ → ℝ
  | q_i :: qr, r_i :: rrest, b_i :: brest, u, v, t =>
      evalUpperRow r_i true q_i (b_i :: brest) u v t +
      evalUpperForm qr rrest brest u v t
  | _, _, _, _, _, _ => 0

theorem evalUpperForm_append
    (Q1 Q2 : List (List Int))
    (r1 r2 b1 b2 : List (List (ℕ × ℕ × ℕ × Int)))
    (hQr : Q1.length = r1.length) (hrb : r1.length = b1.length)
    (u v t : ℝ) :
    evalUpperForm (Q1 ++ Q2) (r1 ++ r2) (b1 ++ b2) u v t =
      evalUpperForm Q1 r1 (b1 ++ b2) u v t + evalUpperForm Q2 r2 b2 u v t := by
  induction Q1 generalizing r1 b1 with
  | nil =>
    cases r1 with
    | nil =>
      cases b1 with
      | nil => simp [evalUpperForm]
      | cons _ _ => simp at hrb
    | cons _ _ => simp at hQr
  | cons q1 qr ih =>
    cases r1 with
    | nil => simp at hQr
    | cons r_hd rrest =>
      cases b1 with
      | nil => simp at hrb
      | cons b_hd brest =>
        simp only [List.length_cons] at hQr hrb
        simp only [List.cons_append, evalUpperForm]
        rw [ih rrest brest (by omega) (by omega)]; ring


def addG13TL (a1 b1 c1 : ℕ) (v1 scale : Int) (g : Grid13) :
    List (ℕ × ℕ × ℕ × Int) → Grid13
  | [] => g
  | (a2, b2, c2, v2) :: rest =>
      addG13TL a1 b1 c1 v1 scale (addG13Prod8 g a1 b1 c1 a2 b2 c2 (scale * v1 * v2)) rest

def addG13LP (g : Grid13) (p q : List (ℕ × ℕ × ℕ × Int)) (scale : Int) : Grid13 :=
  match p with
  | [] => g
  | (a1, b1, c1, v1) :: rest => addG13LP (addG13TL a1 b1 c1 v1 scale g q) rest q scale

def addG13UpperRow (g : Grid13) (r_i : List (ℕ × ℕ × ℕ × Int)) (first : Bool) :
    List Int → List (List (ℕ × ℕ × ℕ × Int)) → Grid13
  | q_ij :: qr, b_j :: br =>
      let w := if first then q_ij else 2 * q_ij
      let g' := if q_ij == 0 then g else addG13LP g r_i b_j w
      addG13UpperRow g' r_i false qr br
  | _, _ => g

def addG13UpperForm (g : Grid13) :
    List (List Int) → List (List (ℕ × ℕ × ℕ × Int)) → List (List (ℕ × ℕ × ℕ × Int)) → Grid13
  | q_i :: qr, r_i :: rrest, b_i :: brest =>
      addG13UpperForm (addG13UpperRow g r_i true q_i (b_i :: brest)) qr rrest brest
  | _, _, _ => g

def addG15TL (a1 b1 c1 : ℕ) (v1 scale : Int) (g : Grid15) :
    List (ℕ × ℕ × ℕ × Int) → Grid15
  | [] => g
  | (a2, b2, c2, v2) :: rest =>
      addG15TL a1 b1 c1 v1 scale (addG15Prod8 g a1 b1 c1 a2 b2 c2 (scale * v1 * v2)) rest

def addG15LP (g : Grid15) (p q : List (ℕ × ℕ × ℕ × Int)) (scale : Int) : Grid15 :=
  match p with
  | [] => g
  | (a1, b1, c1, v1) :: rest => addG15LP (addG15TL a1 b1 c1 v1 scale g q) rest q scale

def addG15UpperRow (g : Grid15) (r_i : List (ℕ × ℕ × ℕ × Int)) (first : Bool) :
    List Int → List (List (ℕ × ℕ × ℕ × Int)) → Grid15
  | q_ij :: qr, b_j :: br =>
      let w := if first then q_ij else 2 * q_ij
      let g' := if q_ij == 0 then g else addG15LP g r_i b_j w
      addG15UpperRow g' r_i false qr br
  | _, _ => g

def addG15UpperForm (g : Grid15) :
    List (List Int) → List (List (ℕ × ℕ × ℕ × Int)) → List (List (ℕ × ℕ × ℕ × Int)) → Grid15
  | q_i :: qr, r_i :: rrest, b_i :: brest =>
      addG15UpperForm (addG15UpperRow g r_i true q_i (b_i :: brest)) qr rrest brest
  | _, _, _ => g

def checkBasisDeg8_8_16 (basis : List (List (ℕ × ℕ × ℕ × Int))) : Bool :=
  basis.all (fun p => p.all (fun x => decide (x.1 < 8 ∧ x.2.1 < 8 ∧ x.2.2.1 < 16)))

theorem basisDeg8_8_16_of_check (basis : List (List (ℕ × ℕ × ℕ × Int)))
    (h : checkBasisDeg8_8_16 basis = true) :
    ∀ p ∈ basis, ∀ x ∈ p, x.1 < 8 ∧ x.2.1 < 8 ∧ x.2.2.1 < 16 := by
  unfold checkBasisDeg8_8_16 at h
  intro p hp x hx
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp h p hp) x hx)

theorem basisDeg16_of_check (basis : List (List (ℕ × ℕ × ℕ × Int)))
    (h : checkBasisDeg16 basis = true) :
    ∀ p ∈ basis, ∀ x ∈ p, x.1 < 16 ∧ x.2.1 < 16 ∧ x.2.2.1 < 16 := by
  unfold checkBasisDeg16 at h
  intro p hp x hx
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp h p hp) x hx)

private theorem evalGrid13_addLP (g : Grid13) (p q : List (ℕ × ℕ × ℕ × Int))
    (hp : ∀ x ∈ p, x.1 < 8 ∧ x.2.1 < 8 ∧ x.2.2.1 < 16)
    (hq : ∀ y ∈ q, y.1 < 8 ∧ y.2.1 < 8 ∧ y.2.2.1 < 16) (scale : Int) (u v t : ℝ) :
    evalGrid13 (addG13LP g p q scale) u v t =
      evalGrid13 g u v t + 8 * (scale : ℝ) * evalCheb3List p u v t * evalCheb3List q u v t := by
  have hTL : ∀ (a1 b1 c1 : ℕ) (v1 : Int) (g0 : Grid13) (qs : List (ℕ × ℕ × ℕ × Int)),
      a1 < 8 → b1 < 8 → c1 < 16 → (∀ y ∈ qs, y.1 < 8 ∧ y.2.1 < 8 ∧ y.2.2.1 < 16) →
      evalGrid13 (addG13TL a1 b1 c1 v1 scale g0 qs) u v t =
        evalGrid13 g0 u v t +
          8 * (scale : ℝ) * ((v1 : ℝ) * (chebT a1 u * chebT b1 v * chebT c1 t)) * evalCheb3List qs u v t := by
    intro a1 b1 c1 v1 g0 qs ha1 hb1 hc1 hqs
    induction qs generalizing g0 with
    | nil => simp [addG13TL, evalCheb3List]
    | cons hd rest ih =>
      rcases hd with ⟨a2, b2, c2, v2⟩
      have hhd := hqs (a2, b2, c2, v2) List.mem_cons_self
      dsimp only at hhd
      have hrest : ∀ y ∈ rest, y.1 < 8 ∧ y.2.1 < 8 ∧ y.2.2.1 < 16 :=
        fun y hy => hqs y (List.mem_cons_of_mem _ hy)
      simp only [addG13TL, evalCheb3List]
      rw [ih _ hrest, evalGrid13_addProd8 _ (by omega) (by omega) (by omega), Int.cast_mul, Int.cast_mul]
      ring
  induction p generalizing g with
  | nil => simp [addG13LP, evalCheb3List]
  | cons hd rest ih =>
    rcases hd with ⟨a1, b1, c1, v1⟩
    have hhd := hp (a1, b1, c1, v1) List.mem_cons_self
    dsimp only at hhd
    have hrest : ∀ x ∈ rest, x.1 < 8 ∧ x.2.1 < 8 ∧ x.2.2.1 < 16 :=
      fun x hx => hp x (List.mem_cons_of_mem _ hx)
    simp only [addG13LP, evalCheb3List]
    rw [ih _ hrest, hTL a1 b1 c1 v1 g q hhd.1 hhd.2.1 hhd.2.2 hq]
    ring

private theorem evalGrid15_addLP (g : Grid15) (p q : List (ℕ × ℕ × ℕ × Int))
    (hp : ∀ x ∈ p, x.1 < 16 ∧ x.2.1 < 16 ∧ x.2.2.1 < 16)
    (hq : ∀ y ∈ q, y.1 < 16 ∧ y.2.1 < 16 ∧ y.2.2.1 < 16) (scale : Int) (u v t : ℝ) :
    evalGrid15 (addG15LP g p q scale) u v t =
      evalGrid15 g u v t + 8 * (scale : ℝ) * evalCheb3List p u v t * evalCheb3List q u v t := by
  have hTL : ∀ (a1 b1 c1 : ℕ) (v1 : Int) (g0 : Grid15) (qs : List (ℕ × ℕ × ℕ × Int)),
      a1 < 16 → b1 < 16 → c1 < 16 → (∀ y ∈ qs, y.1 < 16 ∧ y.2.1 < 16 ∧ y.2.2.1 < 16) →
      evalGrid15 (addG15TL a1 b1 c1 v1 scale g0 qs) u v t =
        evalGrid15 g0 u v t +
          8 * (scale : ℝ) * ((v1 : ℝ) * (chebT a1 u * chebT b1 v * chebT c1 t)) * evalCheb3List qs u v t := by
    intro a1 b1 c1 v1 g0 qs ha1 hb1 hc1 hqs
    induction qs generalizing g0 with
    | nil => simp [addG15TL, evalCheb3List]
    | cons hd rest ih =>
      rcases hd with ⟨a2, b2, c2, v2⟩
      have hhd := hqs (a2, b2, c2, v2) List.mem_cons_self
      dsimp only at hhd
      have hrest : ∀ y ∈ rest, y.1 < 16 ∧ y.2.1 < 16 ∧ y.2.2.1 < 16 :=
        fun y hy => hqs y (List.mem_cons_of_mem _ hy)
      simp only [addG15TL, evalCheb3List]
      rw [ih _ hrest, evalGrid15_addProd8 _ (by omega) (by omega) (by omega), Int.cast_mul, Int.cast_mul]
      ring
  induction p generalizing g with
  | nil => simp [addG15LP, evalCheb3List]
  | cons hd rest ih =>
    rcases hd with ⟨a1, b1, c1, v1⟩
    have hhd := hp (a1, b1, c1, v1) List.mem_cons_self
    dsimp only at hhd
    have hrest : ∀ x ∈ rest, x.1 < 16 ∧ x.2.1 < 16 ∧ x.2.2.1 < 16 :=
      fun x hx => hp x (List.mem_cons_of_mem _ hx)
    simp only [addG15LP, evalCheb3List]
    rw [ih _ hrest, hTL a1 b1 c1 v1 g q hhd.1 hhd.2.1 hhd.2.2 hq]
    ring

private theorem evalGrid13_addUpperRow (g : Grid13) (r_i : List (ℕ × ℕ × ℕ × Int))
    (hr : ∀ x ∈ r_i, x.1 < 8 ∧ x.2.1 < 8 ∧ x.2.2.1 < 16)
    (first : Bool) (q_i : List Int) (bs : List (List (ℕ × ℕ × ℕ × Int)))
    (hbs : ∀ p ∈ bs, ∀ y ∈ p, y.1 < 8 ∧ y.2.1 < 8 ∧ y.2.2.1 < 16) (u v t : ℝ) :
    evalGrid13 (addG13UpperRow g r_i first q_i bs) u v t =
      evalGrid13 g u v t + 8 * evalUpperRow r_i first q_i bs u v t := by
  induction q_i generalizing g first bs with
  | nil => simp [addG13UpperRow, evalUpperRow]
  | cons q_ij qr ih =>
    cases bs with
    | nil => simp [addG13UpperRow, evalUpperRow]
    | cons b_j br =>
      have hbj := hbs b_j List.mem_cons_self
      have hbr : ∀ p ∈ br, ∀ y ∈ p, y.1 < 8 ∧ y.2.1 < 8 ∧ y.2.2.1 < 16 :=
        fun p hp => hbs p (List.mem_cons_of_mem _ hp)
      simp only [addG13UpperRow, evalUpperRow]
      rw [ih _ false br hbr]
      by_cases hq0 : q_ij = 0
      · subst hq0; cases first <;> simp
      · have hqf : (q_ij == 0) = false := beq_false_of_ne hq0
        simp only [hqf, Bool.false_eq_true, ↓reduceIte]
        rw [evalGrid13_addLP _ r_i b_j hr hbj]
        cases first
        · simp only [Bool.false_eq_true, ↓reduceIte, Int.cast_mul, Int.cast_ofNat]; ring
        · simp only [↓reduceIte]; ring

private theorem evalGrid15_addUpperRow (g : Grid15) (r_i : List (ℕ × ℕ × ℕ × Int))
    (hr : ∀ x ∈ r_i, x.1 < 16 ∧ x.2.1 < 16 ∧ x.2.2.1 < 16)
    (first : Bool) (q_i : List Int) (bs : List (List (ℕ × ℕ × ℕ × Int)))
    (hbs : ∀ p ∈ bs, ∀ y ∈ p, y.1 < 16 ∧ y.2.1 < 16 ∧ y.2.2.1 < 16) (u v t : ℝ) :
    evalGrid15 (addG15UpperRow g r_i first q_i bs) u v t =
      evalGrid15 g u v t + 8 * evalUpperRow r_i first q_i bs u v t := by
  induction q_i generalizing g first bs with
  | nil => simp [addG15UpperRow, evalUpperRow]
  | cons q_ij qr ih =>
    cases bs with
    | nil => simp [addG15UpperRow, evalUpperRow]
    | cons b_j br =>
      have hbj := hbs b_j List.mem_cons_self
      have hbr : ∀ p ∈ br, ∀ y ∈ p, y.1 < 16 ∧ y.2.1 < 16 ∧ y.2.2.1 < 16 :=
        fun p hp => hbs p (List.mem_cons_of_mem _ hp)
      simp only [addG15UpperRow, evalUpperRow]
      rw [ih _ false br hbr]
      by_cases hq0 : q_ij = 0
      · subst hq0; cases first <;> simp
      · have hqf : (q_ij == 0) = false := beq_false_of_ne hq0
        simp only [hqf, Bool.false_eq_true, ↓reduceIte]
        rw [evalGrid15_addLP _ r_i b_j hr hbj]
        cases first
        · simp only [Bool.false_eq_true, ↓reduceIte, Int.cast_mul, Int.cast_ofNat]; ring
        · simp only [↓reduceIte]; ring

theorem evalGrid13_addUpperForm (g : Grid13)
    (Q_b : List (List Int)) (r_b b_tail : List (List (ℕ × ℕ × ℕ × Int)))
    (hr : ∀ p ∈ r_b, ∀ x ∈ p, x.1 < 8 ∧ x.2.1 < 8 ∧ x.2.2.1 < 16)
    (hb : ∀ p ∈ b_tail, ∀ y ∈ p, y.1 < 8 ∧ y.2.1 < 8 ∧ y.2.2.1 < 16) (u v t : ℝ) :
    evalGrid13 (addG13UpperForm g Q_b r_b b_tail) u v t =
      evalGrid13 g u v t + 8 * evalUpperForm Q_b r_b b_tail u v t := by
  induction Q_b generalizing g r_b b_tail with
  | nil => simp [addG13UpperForm, evalUpperForm]
  | cons q_i qr ih =>
    cases r_b with
    | nil => simp [addG13UpperForm, evalUpperForm]
    | cons r_i rrest =>
      cases b_tail with
      | nil => simp [addG13UpperForm, evalUpperForm]
      | cons b_i brest =>
        have hri := hr r_i List.mem_cons_self
        have hrr : ∀ p ∈ rrest, ∀ x ∈ p, x.1 < 8 ∧ x.2.1 < 8 ∧ x.2.2.1 < 16 :=
          fun p hp => hr p (List.mem_cons_of_mem _ hp)
        have hbr : ∀ p ∈ brest, ∀ y ∈ p, y.1 < 8 ∧ y.2.1 < 8 ∧ y.2.2.1 < 16 :=
          fun p hp => hb p (List.mem_cons_of_mem _ hp)
        simp only [addG13UpperForm, evalUpperForm]
        rw [ih _ rrest brest hrr hbr, evalGrid13_addUpperRow _ r_i hri true q_i (b_i :: brest) hb]
        ring

theorem evalGrid15_addUpperForm (g : Grid15)
    (Q_b : List (List Int)) (r_b b_tail : List (List (ℕ × ℕ × ℕ × Int)))
    (hr : ∀ p ∈ r_b, ∀ x ∈ p, x.1 < 16 ∧ x.2.1 < 16 ∧ x.2.2.1 < 16)
    (hb : ∀ p ∈ b_tail, ∀ y ∈ p, y.1 < 16 ∧ y.2.1 < 16 ∧ y.2.2.1 < 16) (u v t : ℝ) :
    evalGrid15 (addG15UpperForm g Q_b r_b b_tail) u v t =
      evalGrid15 g u v t + 8 * evalUpperForm Q_b r_b b_tail u v t := by
  induction Q_b generalizing g r_b b_tail with
  | nil => simp [addG15UpperForm, evalUpperForm]
  | cons q_i qr ih =>
    cases r_b with
    | nil => simp [addG15UpperForm, evalUpperForm]
    | cons r_i rrest =>
      cases b_tail with
      | nil => simp [addG15UpperForm, evalUpperForm]
      | cons b_i brest =>
        have hri := hr r_i List.mem_cons_self
        have hrr : ∀ p ∈ rrest, ∀ x ∈ p, x.1 < 16 ∧ x.2.1 < 16 ∧ x.2.2.1 < 16 :=
          fun p hp => hr p (List.mem_cons_of_mem _ hp)
        have hbr : ∀ p ∈ brest, ∀ y ∈ p, y.1 < 16 ∧ y.2.1 < 16 ∧ y.2.2.1 < 16 :=
          fun p hp => hb p (List.mem_cons_of_mem _ hp)
        simp only [addG15UpperForm, evalUpperForm]
        rw [ih _ rrest brest hrr hbr, evalGrid15_addUpperRow _ r_i hri true q_i (b_i :: brest) hb]
        ring

theorem eval_upper_band_compress_g13
    (Q_b : List (List Int)) (r_b b_tail : List (List (ℕ × ℕ × ℕ × Int)))
    (H_b : List (ℕ × ℕ × ℕ × Int))
    (hr : checkBasisDeg8_8_16 r_b = true)
    (hb : checkBasisDeg8_8_16 b_tail = true)
    (hH : checkListDeg13 H_b = true)
    (hzero : grid13AllZero (addG13Scaled (addG13UpperForm grid13Zero Q_b r_b b_tail) H_b (-1)) = true)
    (u v t : ℝ) :
    8 * evalUpperForm Q_b r_b b_tail u v t = evalCheb3List H_b u v t := by
  have hz := evalGrid13_eq_zero_of_allZero _ hzero u v t
  rw [evalGrid13_addScaled _ H_b (listDeg13_of_check H_b hH),
      evalGrid13_addUpperForm _ Q_b r_b b_tail (basisDeg8_8_16_of_check r_b hr) (basisDeg8_8_16_of_check b_tail hb),
      evalGrid13_zero] at hz
  simp only [Int.cast_neg, Int.cast_one, zero_add] at hz
  linarith

theorem eval_upper_band_compress_g15
    (Q_b : List (List Int)) (r_b b_tail : List (List (ℕ × ℕ × ℕ × Int)))
    (H_b : List (ℕ × ℕ × ℕ × Int))
    (hr : checkBasisDeg16 r_b = true)
    (hb : checkBasisDeg16 b_tail = true)
    (hH : checkListDeg32 H_b = true)
    (hzero : grid15AllZero (addG15Scaled (addG15UpperForm grid15Zero Q_b r_b b_tail) H_b (-1)) = true)
    (u v t : ℝ) :
    8 * evalUpperForm Q_b r_b b_tail u v t = evalCheb3List H_b u v t := by
  have hz := evalGrid15_eq_zero_of_allZero _ hzero u v t
  rw [evalGrid15_addScaled _ H_b (listDeg32_of_check H_b hH),
      evalGrid15_addUpperForm _ Q_b r_b b_tail (basisDeg16_of_check r_b hr) (basisDeg16_of_check b_tail hb),
      evalGrid15_zero] at hz
  simp only [Int.cast_neg, Int.cast_one, zero_add] at hz
  linarith


def checkGramUpperBand : List (List Int) → List (List Int) → Bool
  | _, [] => true
  | r_i :: lrest, q_i :: qrest =>
      if checkRowMatch r_i (r_i :: lrest) q_i then checkGramUpperBand lrest qrest else false
  | [], _ :: _ => false

theorem checkGramUpperBand_append (L1 L2 Q1 Q2 : List (List Int))
    (hlen : L1.length = Q1.length)
    (h1 : checkGramUpperBand (L1 ++ L2) Q1 = true)
    (h2 : checkGramUpperBand L2 Q2 = true) :
    checkGramUpperBand (L1 ++ L2) (Q1 ++ Q2) = true := by
  induction L1 generalizing Q1 with
  | nil =>
    cases Q1 with
    | nil => simpa using h2
    | cons _ _ => simp at hlen
  | cons r lrest ih =>
    cases Q1 with
    | nil => simp at hlen
    | cons q qrest =>
      simp only [List.length_cons] at hlen
      simp only [List.cons_append, checkGramUpperBand] at h1 ⊢
      split at h1
      · rename_i hm
        simp only [hm, ↓reduceIte]
        exact ih qrest (by omega) h1
      · simp at h1

private theorem evalUpperRow_eq_dot_sum (r_i : List Int) (p_i : List (ℕ × ℕ × ℕ × Int))
    (first : Bool) (L_tail : List (List Int)) (q_i : List Int) (b_tail : List (List (ℕ × ℕ × ℕ × Int)))
    (hmatch : checkRowMatch r_i L_tail q_i = true) (hlen : L_tail.length = b_tail.length)
    (u v t : ℝ) :
    evalUpperRow p_i first q_i b_tail u v t =
      (if first then
        match L_tail, b_tail with
        | r0 :: lr, b0 :: br =>
            (dotListInt r_i r0 0 : ℝ) * evalCheb3List p_i u v t * evalCheb3List b0 u v t +
              2 * ∑ k ∈ Finset.range lr.length,
                (dotListInt r_i (lr.getD k []) 0 : ℝ) * evalCheb3List p_i u v t * evalCheb3List (br.getD k []) u v t
        | _, _ => 0
      else
        2 * ∑ k ∈ Finset.range L_tail.length,
          (dotListInt r_i (L_tail.getD k []) 0 : ℝ) * evalCheb3List p_i u v t * evalCheb3List (b_tail.getD k []) u v t) := by
  induction L_tail generalizing first q_i b_tail with
  | nil =>
    cases q_i with
    | nil => cases b_tail <;> cases first <;> simp [evalUpperRow]
    | cons _ _ => simp [checkRowMatch] at hmatch
  | cons r0 lr ih =>
    cases q_i with
    | nil => simp [checkRowMatch] at hmatch
    | cons q0 qr =>
      cases b_tail with
      | nil => simp at hlen
      | cons b0 br =>
        simp only [List.length_cons] at hlen
        simp only [checkRowMatch] at hmatch
        split at hmatch
        · rename_i hq0
          simp only [beq_iff_eq] at hq0
          have hih := ih false qr br hmatch (by omega)
          simp only [Bool.false_eq_true, ↓reduceIte] at hih
          cases first
          · simp only [Bool.false_eq_true, ↓reduceIte, evalUpperRow, hih, hq0,
              List.length_cons, Finset.sum_range_succ', List.getD_cons_zero, List.getD_cons_succ]
            ring
          · simp only [↓reduceIte, evalUpperRow, hih, hq0]
        · simp at hmatch

private theorem evalUpperForm_eq_full_dot_sum (L Q_up : List (List Int))
    (basis : List (List (ℕ × ℕ × ℕ × Int)))
    (hgram : checkGramUpperBand L Q_up = true)
    (hQL : Q_up.length = L.length) (hLb : L.length = basis.length) (u v t : ℝ) :
    evalUpperForm Q_up basis basis u v t =
      ∑ i ∈ Finset.range L.length, ∑ j ∈ Finset.range L.length,
        evalCheb3List (basis.getD i []) u v t * evalCheb3List (basis.getD j []) u v t *
          (dotListInt (L.getD i []) (L.getD j []) 0 : ℝ) := by
  induction L generalizing Q_up basis with
  | nil =>
    cases Q_up <;> cases basis <;> simp at hQL hLb ⊢
    rfl
  | cons r0 lr ih =>
    cases Q_up with
    | nil => simp at hQL
    | cons q0 qr =>
      cases basis with
      | nil => simp at hLb
      | cons b0 br =>
        simp only [List.length_cons] at hQL hLb
        simp only [checkGramUpperBand] at hgram
        split at hgram
        · rename_i hmatch
          simp only [evalUpperForm]
          rw [ih qr br hgram (by omega) (by omega),
              evalUpperRow_eq_dot_sum r0 b0 true (r0 :: lr) q0 (b0 :: br) hmatch (by simp; omega)]
          simp only [↓reduceIte, List.length_cons, Finset.sum_range_succ',
            List.getD_cons_zero, List.getD_cons_succ]
          have hsym : ∑ k ∈ Finset.range lr.length,
              evalCheb3List (br.getD k []) u v t * evalCheb3List b0 u v t *
                (dotListInt (lr.getD k []) r0 0 : ℝ) =
              ∑ k ∈ Finset.range lr.length,
                (dotListInt r0 (lr.getD k []) 0 : ℝ) * evalCheb3List b0 u v t *
                  evalCheb3List (br.getD k []) u v t := by
            apply Finset.sum_congr rfl; intro k _
            rw [dotListInt_comm (lr.getD k []) r0]; ring
          have hrow : ∑ k ∈ Finset.range lr.length,
              evalCheb3List b0 u v t * evalCheb3List (br.getD k []) u v t *
                (dotListInt r0 (lr.getD k []) 0 : ℝ) =
              ∑ k ∈ Finset.range lr.length,
                (dotListInt r0 (lr.getD k []) 0 : ℝ) * evalCheb3List b0 u v t *
                  evalCheb3List (br.getD k []) u v t := by
            apply Finset.sum_congr rfl; intro k _; ring
          rw [Finset.sum_add_distrib, hsym, hrow]; ring
        · simp at hgram

theorem evalUpperForm_nonneg_of_gramUpper (L Q_up : List (List Int)) (m_cols : ℕ)
    (basis : List (List (ℕ × ℕ × ℕ × Int)))
    (hgram : checkGramUpperBand L Q_up = true)
    (hrow : checkRowLens L m_cols = true)
    (hQL : Q_up.length = L.length) (hLb : L.length = basis.length)
    (u v t : ℝ) :
    0 ≤ evalUpperForm Q_up basis basis u v t := by
  rw [evalUpperForm_eq_full_dot_sum L Q_up basis hgram hQL hLb u v t]
  have hrl := rowLens_of_checkRowLens L m_cols hrow
  have hgram_nn := gram_LLT_nonneg L.length m_cols
    (fun i k => (getInt (L.getD i.val []) k.val : ℝ))
    (fun i => evalCheb3List (basis.getD i.val []) u v t)
  have hdot : ∀ i j : Fin L.length,
      (dotListInt (L.getD i.val []) (L.getD j.val []) 0 : ℝ) =
        ∑ k : Fin m_cols, (getInt (L.getD i.val []) k.val : ℝ) * (getInt (L.getD j.val []) k.val : ℝ) := by
    intro i j
    have hi : (L.getD i.val []).length ≤ m_cols := by
      have hmem : L.getD i.val [] ∈ L := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem i.isLt, Option.getD_some]
        exact List.getElem_mem i.isLt
      exact hrl _ hmem
    have hj : (L.getD j.val []).length ≤ m_cols := by
      have hmem : L.getD j.val [] ∈ L := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem j.isLt, Option.getD_some]
        exact List.getElem_mem j.isLt
      exact hrl _ hmem
    rw [dotListInt_eq_sum (L.getD i.val []) (L.getD j.val []) m_cols hi hj, ← Fin.sum_univ_eq_sum_range]
  rw [← Fin.sum_univ_eq_sum_range]
  have hrew : (∑ i : Fin L.length, ∑ j ∈ Finset.range L.length,
      evalCheb3List (basis.getD i.val []) u v t * evalCheb3List (basis.getD j []) u v t *
        (dotListInt (L.getD i.val []) (L.getD j []) 0 : ℝ)) =
      ∑ i : Fin L.length, ∑ j : Fin L.length,
        evalCheb3List (basis.getD i.val []) u v t * evalCheb3List (basis.getD j.val []) u v t *
          (∑ k : Fin m_cols, (getInt (L.getD i.val []) k.val : ℝ) * (getInt (L.getD j.val []) k.val : ℝ)) := by
    apply Finset.sum_congr rfl; intro i _
    rw [← Fin.sum_univ_eq_sum_range]
    apply Finset.sum_congr rfl; intro j _
    rw [hdot i j]
  rw [hrew]; exact hgram_nn


def swapVTCheb3 (p : List (ℕ × ℕ × ℕ × Int)) : List (ℕ × ℕ × ℕ × Int) :=
  p.map (fun x => (x.1, x.2.2.1, x.2.1, x.2.2.2))

def swapUTCheb3 (p : List (ℕ × ℕ × ℕ × Int)) : List (ℕ × ℕ × ℕ × Int) :=
  p.map (fun x => (x.2.2.1, x.2.1, x.1, x.2.2.2))

def rot1Cheb3 (p : List (ℕ × ℕ × ℕ × Int)) : List (ℕ × ℕ × ℕ × Int) :=
  p.map (fun x => (x.2.2.1, x.1, x.2.1, x.2.2.2))

def rot2Cheb3 (p : List (ℕ × ℕ × ℕ × Int)) : List (ℕ × ℕ × ℕ × Int) :=
  p.map (fun x => (x.2.1, x.2.2.1, x.1, x.2.2.2))

def scaleCheb3 (c : Int) (p : List (ℕ × ℕ × ℕ × Int)) : List (ℕ × ℕ × ℕ × Int) :=
  p.map (fun x => (x.1, x.2.1, x.2.2.1, c * x.2.2.2))

theorem evalCheb3List_swapVT (p : List (ℕ × ℕ × ℕ × Int)) (u v t : ℝ) :
    evalCheb3List (swapVTCheb3 p) u v t = evalCheb3List p u t v := by
  induction p with
  | nil => rfl
  | cons hd rest ih =>
    rcases hd with ⟨a, b, c, val⟩
    change evalCheb3List ((a, c, b, val) :: swapVTCheb3 rest) u v t = evalCheb3List ((a, b, c, val) :: rest) u t v
    simp only [evalCheb3List, ih]; ring

theorem evalCheb3List_swapUT (p : List (ℕ × ℕ × ℕ × Int)) (u v t : ℝ) :
    evalCheb3List (swapUTCheb3 p) u v t = evalCheb3List p t v u := by
  induction p with
  | nil => rfl
  | cons hd rest ih =>
    rcases hd with ⟨a, b, c, val⟩
    change evalCheb3List ((c, b, a, val) :: swapUTCheb3 rest) u v t = evalCheb3List ((a, b, c, val) :: rest) t v u
    simp only [evalCheb3List, ih]; ring

theorem evalCheb3List_rot1 (p : List (ℕ × ℕ × ℕ × Int)) (u v t : ℝ) :
    evalCheb3List (rot1Cheb3 p) u v t = evalCheb3List p v t u := by
  induction p with
  | nil => rfl
  | cons hd rest ih =>
    rcases hd with ⟨a, b, c, val⟩
    change evalCheb3List ((c, a, b, val) :: rot1Cheb3 rest) u v t = evalCheb3List ((a, b, c, val) :: rest) v t u
    simp only [evalCheb3List, ih]; ring

theorem evalCheb3List_rot2 (p : List (ℕ × ℕ × ℕ × Int)) (u v t : ℝ) :
    evalCheb3List (rot2Cheb3 p) u v t = evalCheb3List p t u v := by
  induction p with
  | nil => rfl
  | cons hd rest ih =>
    rcases hd with ⟨a, b, c, val⟩
    change evalCheb3List ((b, c, a, val) :: rot2Cheb3 rest) u v t = evalCheb3List ((a, b, c, val) :: rest) t u v
    simp only [evalCheb3List, ih]; ring

theorem evalCheb3List_scale (c : Int) (p : List (ℕ × ℕ × ℕ × Int)) (u v t : ℝ) :
    evalCheb3List (scaleCheb3 c p) u v t = (c : ℝ) * evalCheb3List p u v t := by
  induction p with
  | nil => simp [scaleCheb3, evalCheb3List]
  | cons hd rest ih =>
    rcases hd with ⟨a, b, cc, val⟩
    change evalCheb3List ((a, b, cc, c * val) :: scaleCheb3 c rest) u v t =
      (c : ℝ) * evalCheb3List ((a, b, cc, val) :: rest) u v t
    simp only [evalCheb3List, ih, Int.cast_mul]; ring

theorem evalCheb3List_append (p q : List (ℕ × ℕ × ℕ × Int)) (u v t : ℝ) :
    evalCheb3List (p ++ q) u v t = evalCheb3List p u v t + evalCheb3List q u v t := by
  induction p with
  | nil => simp [evalCheb3List]
  | cons hd rest ih =>
    rcases hd with ⟨a, b, c, val⟩
    simp only [List.cons_append, evalCheb3List, ih]; ring

def insertCheb3 (a b c : ℕ) (v : Int) : List (ℕ × ℕ × ℕ × Int) → List (ℕ × ℕ × ℕ × Int)
  | [] => if v == 0 then [] else [(a, b, c, v)]
  | (a', b', c', v') :: rest =>
      if a == a' && b == b' && c == c' then
        let nv := v + v'
        if nv == 0 then rest else (a', b', c', nv) :: rest
      else if (a < a') || (a == a' && b < b') || (a == a' && b == b' && c < c') then
        if v == 0 then (a', b', c', v') :: rest
        else (a, b, c, v) :: (a', b', c', v') :: rest
      else
        (a', b', c', v') :: insertCheb3 a b c v rest

def normCheb3 : List (ℕ × ℕ × ℕ × Int) → List (ℕ × ℕ × ℕ × Int)
  | [] => []
  | (a, b, c, v) :: rest => insertCheb3 a b c v (normCheb3 rest)

theorem evalCheb3List_insertCheb3 (a b c : ℕ) (val : Int) (p : List (ℕ × ℕ × ℕ × Int)) (u v t : ℝ) :
    evalCheb3List (insertCheb3 a b c val p) u v t =
      (val : ℝ) * (chebT a u * chebT b v * chebT c t) + evalCheb3List p u v t := by
  induction p with
  | nil =>
    unfold insertCheb3
    by_cases hv : val = 0
    · subst hv; simp [evalCheb3List]
    · have hvf : (val == 0) = false := beq_false_of_ne hv
      simp [hvf, evalCheb3List]
  | cons hd rest ih =>
    rcases hd with ⟨a', b', c', v'⟩
    unfold insertCheb3
    by_cases heq : (a == a' && b == b' && c == c') = true
    · simp only [heq, ↓reduceIte]
      have ha : a = a' := by simp only [Bool.and_eq_true, beq_iff_eq] at heq; exact heq.1.1
      have hb : b = b' := by simp only [Bool.and_eq_true, beq_iff_eq] at heq; exact heq.1.2
      have hc : c = c' := by simp only [Bool.and_eq_true, beq_iff_eq] at heq; exact heq.2
      subst ha; subst hb; subst hc
      by_cases hsum : val + v' = 0
      · have hsum_r : (val : ℝ) + (v' : ℝ) = 0 := by exact_mod_cast hsum
        simp only [hsum, beq_self_eq_true, ↓reduceIte, evalCheb3List]
        linear_combination -(chebT a u * chebT b v * chebT c t) * hsum_r
      · have hsf : (val + v' == 0) = false := beq_false_of_ne hsum
        simp only [hsf, Bool.false_eq_true, ↓reduceIte, evalCheb3List, Int.cast_add]; ring
    · simp only [heq, Bool.false_eq_true, ↓reduceIte]
      split_ifs with _ hv0
      · have hv : val = 0 := beq_iff_eq.mp hv0
        subst hv; simp [evalCheb3List]
      · simp [evalCheb3List]
      · simp only [evalCheb3List, ih]; ring

theorem evalCheb3List_normCheb3 (p : List (ℕ × ℕ × ℕ × Int)) (u v t : ℝ) :
    evalCheb3List (normCheb3 p) u v t = evalCheb3List p u v t := by
  induction p with
  | nil => rfl
  | cons hd rest ih =>
    rcases hd with ⟨a, b, c, val⟩
    simp only [normCheb3, evalCheb3List_insertCheb3, ih, evalCheb3List]

def checkPolyEqTiny (p q : List (ℕ × ℕ × ℕ × Int)) : Bool :=
  normCheb3 p == normCheb3 q

theorem evalCheb3List_eq_of_tiny {p q : List (ℕ × ℕ × ℕ × Int)} (h : checkPolyEqTiny p q = true) (u v t : ℝ) :
    evalCheb3List p u v t = evalCheb3List q u v t := by
  unfold checkPolyEqTiny at h
  rw [beq_iff_eq] at h
  rw [← evalCheb3List_normCheb3 p, ← evalCheb3List_normCheb3 q, h]


def checkZ2UVRep (sgn : Int) :
    List (List (ℕ × ℕ × ℕ × Int)) → List (List (ℕ × ℕ × ℕ × Int)) → Bool
  | [], [] => true
  | r :: rrest, b :: brest =>
      checkPolyEqTiny (scaleCheb3 2 b) (r ++ scaleCheb3 sgn (swapUVCheb3 r)) &&
      checkPolyEqTiny (swapUVCheb3 b) (scaleCheb3 sgn b) &&
      checkZ2UVRep sgn rrest brest
  | _, _ => false

theorem evalUpperForm_z2UV_lift (sgn : Int) (_hsgn : sgn * sgn = 1)
    (Q_up : List (List Int)) (rep basis : List (List (ℕ × ℕ × ℕ × Int)))
    (hrep : checkZ2UVRep sgn rep basis = true) (u v t : ℝ) :
    2 * evalUpperForm Q_up basis basis u v t =
      evalUpperForm Q_up rep basis u v t + evalUpperForm Q_up rep basis v u t := by
  have hrow : ∀ (r_i b_i : List (ℕ × ℕ × ℕ × Int)) (first : Bool)
      (q_i : List Int) (bs : List (List (ℕ × ℕ × ℕ × Int))),
      (2 * evalCheb3List b_i u v t = evalCheb3List r_i u v t + (sgn : ℝ) * evalCheb3List r_i v u t) →
      (∀ p ∈ bs, evalCheb3List p v u t = (sgn : ℝ) * evalCheb3List p u v t) →
      2 * evalUpperRow b_i first q_i bs u v t =
        evalUpperRow r_i first q_i bs u v t + evalUpperRow r_i first q_i bs v u t := by
    intro r_i b_i first q_i bs hbi hbs
    induction q_i generalizing first bs with
    | nil => simp [evalUpperRow]
    | cons q0 qr ih =>
      cases bs with
      | nil => simp [evalUpperRow]
      | cons b0 br =>
        have hb0 := hbs b0 List.mem_cons_self
        have hbr : ∀ p ∈ br, evalCheb3List p v u t = (sgn : ℝ) * evalCheb3List p u v t :=
          fun p hp => hbs p (List.mem_cons_of_mem _ hp)
        simp only [evalUpperRow]
        rw [mul_add, ih false br hbr, hb0]
        cases first
        · simp only [Bool.false_eq_true, ↓reduceIte]
          linear_combination (2 * (q0 : ℝ) * evalCheb3List b0 u v t) * hbi
        · simp only [↓reduceIte]
          linear_combination ((q0 : ℝ) * evalCheb3List b0 u v t) * hbi
  have hsym_all : ∀ rs bs, checkZ2UVRep sgn rs bs = true →
      ∀ p ∈ bs, evalCheb3List p v u t = (sgn : ℝ) * evalCheb3List p u v t := by
    intro rs bs hc
    induction rs generalizing bs with
    | nil => cases bs <;> simp [checkZ2UVRep] at hc ⊢
    | cons r rr ih =>
      cases bs with
      | nil => simp [checkZ2UVRep] at hc
      | cons b br =>
        simp only [checkZ2UVRep, Bool.and_eq_true] at hc
        intro p hp
        rcases List.mem_cons.mp hp with rfl | hmem
        · have h := evalCheb3List_eq_of_tiny hc.1.2 u v t
          rw [evalCheb3List_swapUV, evalCheb3List_scale] at h; exact h
        · exact ih br hc.2 p hmem
  induction Q_up generalizing rep basis with
  | nil => simp [evalUpperForm]
  | cons q0 qr ih =>
    cases rep with
    | nil => cases basis <;> simp [checkZ2UVRep, evalUpperForm] at hrep ⊢
    | cons r0 rrest =>
      cases basis with
      | nil => simp [evalUpperForm]
      | cons b0 brest =>
        simp only [checkZ2UVRep, Bool.and_eq_true] at hrep
        have hbi : 2 * evalCheb3List b0 u v t = evalCheb3List r0 u v t + (sgn : ℝ) * evalCheb3List r0 v u t := by
          have h := evalCheb3List_eq_of_tiny hrep.1.1 u v t
          rw [evalCheb3List_scale, evalCheb3List_append, evalCheb3List_scale, evalCheb3List_swapUV] at h
          simpa using h
        have hbs : ∀ p ∈ (b0 :: brest), evalCheb3List p v u t = (sgn : ℝ) * evalCheb3List p u v t := by
          intro p hp
          rcases List.mem_cons.mp hp with rfl | hmem
          · have h := evalCheb3List_eq_of_tiny hrep.1.2 u v t
            rw [evalCheb3List_swapUV, evalCheb3List_scale] at h; exact h
          · exact hsym_all rrest brest hrep.2 p hmem
        simp only [evalUpperForm]
        rw [mul_add, hrow r0 b0 true q0 (b0 :: brest) hbi hbs, ih rrest brest hrep.2]; ring


def checkZ2VTRep (sgn : Int) :
    List (List (ℕ × ℕ × ℕ × Int)) → List (List (ℕ × ℕ × ℕ × Int)) → Bool
  | [], [] => true
  | r :: rrest, b :: brest =>
      checkPolyEqTiny (scaleCheb3 2 b) (r ++ scaleCheb3 sgn (swapVTCheb3 r)) &&
      checkPolyEqTiny (swapVTCheb3 b) (scaleCheb3 sgn b) &&
      checkZ2VTRep sgn rrest brest
  | _, _ => false

theorem evalUpperForm_z2VT_lift (sgn : Int) (_hsgn : sgn * sgn = 1)
    (Q_up : List (List Int)) (rep basis : List (List (ℕ × ℕ × ℕ × Int)))
    (hrep : checkZ2VTRep sgn rep basis = true) (u v t : ℝ) :
    2 * evalUpperForm Q_up basis basis u v t =
      evalUpperForm Q_up rep basis u v t + evalUpperForm Q_up rep basis u t v := by
  have hrow : ∀ (r_i b_i : List (ℕ × ℕ × ℕ × Int)) (first : Bool)
      (q_i : List Int) (bs : List (List (ℕ × ℕ × ℕ × Int))),
      (2 * evalCheb3List b_i u v t = evalCheb3List r_i u v t + (sgn : ℝ) * evalCheb3List r_i u t v) →
      (∀ p ∈ bs, evalCheb3List p u t v = (sgn : ℝ) * evalCheb3List p u v t) →
      2 * evalUpperRow b_i first q_i bs u v t =
        evalUpperRow r_i first q_i bs u v t + evalUpperRow r_i first q_i bs u t v := by
    intro r_i b_i first q_i bs hbi hbs
    induction q_i generalizing first bs with
    | nil => simp [evalUpperRow]
    | cons q0 qr ih =>
      cases bs with
      | nil => simp [evalUpperRow]
      | cons b0 br =>
        have hb0 := hbs b0 List.mem_cons_self
        have hbr : ∀ p ∈ br, evalCheb3List p u t v = (sgn : ℝ) * evalCheb3List p u v t :=
          fun p hp => hbs p (List.mem_cons_of_mem _ hp)
        simp only [evalUpperRow]
        rw [mul_add, ih false br hbr, hb0]
        cases first
        · simp only [Bool.false_eq_true, ↓reduceIte]
          linear_combination (2 * (q0 : ℝ) * evalCheb3List b0 u v t) * hbi
        · simp only [↓reduceIte]
          linear_combination ((q0 : ℝ) * evalCheb3List b0 u v t) * hbi
  have hsym_all : ∀ rs bs, checkZ2VTRep sgn rs bs = true →
      ∀ p ∈ bs, evalCheb3List p u t v = (sgn : ℝ) * evalCheb3List p u v t := by
    intro rs bs hc
    induction rs generalizing bs with
    | nil => cases bs <;> simp [checkZ2VTRep] at hc ⊢
    | cons r rr ih =>
      cases bs with
      | nil => simp [checkZ2VTRep] at hc
      | cons b br =>
        simp only [checkZ2VTRep, Bool.and_eq_true] at hc
        intro p hp
        rcases List.mem_cons.mp hp with rfl | hmem
        · have h := evalCheb3List_eq_of_tiny hc.1.2 u v t
          rw [evalCheb3List_swapVT, evalCheb3List_scale] at h; exact h
        · exact ih br hc.2 p hmem
  induction Q_up generalizing rep basis with
  | nil => simp [evalUpperForm]
  | cons q0 qr ih =>
    cases rep with
    | nil => cases basis <;> simp [checkZ2VTRep, evalUpperForm] at hrep ⊢
    | cons r0 rrest =>
      cases basis with
      | nil => simp [evalUpperForm]
      | cons b0 brest =>
        simp only [checkZ2VTRep, Bool.and_eq_true] at hrep
        have hbi : 2 * evalCheb3List b0 u v t = evalCheb3List r0 u v t + (sgn : ℝ) * evalCheb3List r0 u t v := by
          have h := evalCheb3List_eq_of_tiny hrep.1.1 u v t
          rw [evalCheb3List_scale, evalCheb3List_append, evalCheb3List_scale, evalCheb3List_swapVT] at h
          simpa using h
        have hbs : ∀ p ∈ (b0 :: brest), evalCheb3List p u t v = (sgn : ℝ) * evalCheb3List p u v t := by
          intro p hp
          rcases List.mem_cons.mp hp with rfl | hmem
          · have h := evalCheb3List_eq_of_tiny hrep.1.2 u v t
            rw [evalCheb3List_swapVT, evalCheb3List_scale] at h; exact h
          · exact hsym_all rrest brest hrep.2 p hmem
        simp only [evalUpperForm]
        rw [mul_add, hrow r0 b0 true q0 (b0 :: brest) hbi hbs, ih rrest brest hrep.2]; ring


def symS3Cheb3 (sgn : Int) (p : List (ℕ × ℕ × ℕ × Int)) : List (ℕ × ℕ × ℕ × Int) :=
  p ++ rot1Cheb3 p ++ rot2Cheb3 p ++
    scaleCheb3 sgn (swapUVCheb3 p ++ swapVTCheb3 p ++ swapUTCheb3 p)

theorem evalCheb3List_symS3 (sgn : Int) (p : List (ℕ × ℕ × ℕ × Int)) (u v t : ℝ) :
    evalCheb3List (symS3Cheb3 sgn p) u v t =
      evalCheb3List p u v t + evalCheb3List p v t u + evalCheb3List p t u v +
      (sgn : ℝ) * (evalCheb3List p v u t + evalCheb3List p u t v + evalCheb3List p t v u) := by
  unfold symS3Cheb3
  simp only [evalCheb3List_append, evalCheb3List_scale, evalCheb3List_rot1, evalCheb3List_rot2,
    evalCheb3List_swapUV, evalCheb3List_swapVT, evalCheb3List_swapUT]

def checkS3Rep (sgn : Int) :
    List (List (ℕ × ℕ × ℕ × Int)) → List (List (ℕ × ℕ × ℕ × Int)) → Bool
  | [], [] => true
  | r :: rrest, b :: brest =>
      checkPolyEqTiny b (symS3Cheb3 sgn r) &&
      checkPolyEqTiny (rot1Cheb3 b) b &&
      checkPolyEqTiny (rot2Cheb3 b) b &&
      checkPolyEqTiny (swapUVCheb3 b) (scaleCheb3 sgn b) &&
      checkPolyEqTiny (swapVTCheb3 b) (scaleCheb3 sgn b) &&
      checkPolyEqTiny (swapUTCheb3 b) (scaleCheb3 sgn b) &&
      checkS3Rep sgn rrest brest
  | _, _ => false

theorem evalUpperForm_s3_lift (sgn : Int) (_hsgn : sgn * sgn = 1)
    (Q_up : List (List Int)) (rep basis : List (List (ℕ × ℕ × ℕ × Int)))
    (hrep : checkS3Rep sgn rep basis = true) (u v t : ℝ) :
    evalUpperForm Q_up basis basis u v t =
      evalUpperForm Q_up rep basis u v t + evalUpperForm Q_up rep basis v t u +
      evalUpperForm Q_up rep basis t u v + evalUpperForm Q_up rep basis v u t +
      evalUpperForm Q_up rep basis u t v + evalUpperForm Q_up rep basis t v u := by
  have hrow : ∀ (r_i b_i : List (ℕ × ℕ × ℕ × Int)) (first : Bool)
      (q_i : List Int) (bs : List (List (ℕ × ℕ × ℕ × Int))),
      (evalCheb3List b_i u v t =
        evalCheb3List r_i u v t + evalCheb3List r_i v t u + evalCheb3List r_i t u v +
        (sgn : ℝ) * (evalCheb3List r_i v u t + evalCheb3List r_i u t v + evalCheb3List r_i t v u)) →
      (∀ p ∈ bs,
        evalCheb3List p v t u = evalCheb3List p u v t ∧
        evalCheb3List p t u v = evalCheb3List p u v t ∧
        evalCheb3List p v u t = (sgn : ℝ) * evalCheb3List p u v t ∧
        evalCheb3List p u t v = (sgn : ℝ) * evalCheb3List p u v t ∧
        evalCheb3List p t v u = (sgn : ℝ) * evalCheb3List p u v t) →
      evalUpperRow b_i first q_i bs u v t =
        evalUpperRow r_i first q_i bs u v t + evalUpperRow r_i first q_i bs v t u +
        evalUpperRow r_i first q_i bs t u v + evalUpperRow r_i first q_i bs v u t +
        evalUpperRow r_i first q_i bs u t v + evalUpperRow r_i first q_i bs t v u := by
    intro r_i b_i first q_i bs hbi hbs
    induction q_i generalizing first bs with
    | nil => simp [evalUpperRow]
    | cons q0 qr ih =>
      cases bs with
      | nil => simp [evalUpperRow]
      | cons b0 br =>
        have hb0 := hbs b0 List.mem_cons_self
        have hbr : ∀ p ∈ br,
            evalCheb3List p v t u = evalCheb3List p u v t ∧
            evalCheb3List p t u v = evalCheb3List p u v t ∧
            evalCheb3List p v u t = (sgn : ℝ) * evalCheb3List p u v t ∧
            evalCheb3List p u t v = (sgn : ℝ) * evalCheb3List p u v t ∧
            evalCheb3List p t v u = (sgn : ℝ) * evalCheb3List p u v t :=
          fun p hp => hbs p (List.mem_cons_of_mem _ hp)
        simp only [evalUpperRow]
        rw [ih false br hbr, hb0.1, hb0.2.1, hb0.2.2.1, hb0.2.2.2.1, hb0.2.2.2.2]
        cases first
        · simp only [Bool.false_eq_true, ↓reduceIte]
          linear_combination (2 * (q0 : ℝ) * evalCheb3List b0 u v t) * hbi
        · simp only [↓reduceIte]
          linear_combination ((q0 : ℝ) * evalCheb3List b0 u v t) * hbi
  have hsym_all : ∀ rs bs, checkS3Rep sgn rs bs = true →
      ∀ p ∈ bs,
        evalCheb3List p v t u = evalCheb3List p u v t ∧
        evalCheb3List p t u v = evalCheb3List p u v t ∧
        evalCheb3List p v u t = (sgn : ℝ) * evalCheb3List p u v t ∧
        evalCheb3List p u t v = (sgn : ℝ) * evalCheb3List p u v t ∧
        evalCheb3List p t v u = (sgn : ℝ) * evalCheb3List p u v t := by
    intro rs bs hc
    induction rs generalizing bs with
    | nil => cases bs <;> simp [checkS3Rep] at hc ⊢
    | cons r rr ih =>
      cases bs with
      | nil => simp [checkS3Rep] at hc
      | cons b br =>
        simp only [checkS3Rep, Bool.and_eq_true] at hc
        rcases hc with ⟨⟨⟨⟨⟨⟨_, hr1⟩, hr2⟩, hsuv⟩, hsvt⟩, hsut⟩, hrest⟩
        intro p hp
        rcases List.mem_cons.mp hp with rfl | hmem
        · refine ⟨?_, ?_, ?_, ?_, ?_⟩
          · simpa [evalCheb3List_rot1] using evalCheb3List_eq_of_tiny hr1 u v t
          · simpa [evalCheb3List_rot2] using evalCheb3List_eq_of_tiny hr2 u v t
          · simpa [evalCheb3List_swapUV, evalCheb3List_scale] using evalCheb3List_eq_of_tiny hsuv u v t
          · simpa [evalCheb3List_swapVT, evalCheb3List_scale] using evalCheb3List_eq_of_tiny hsvt u v t
          · simpa [evalCheb3List_swapUT, evalCheb3List_scale] using evalCheb3List_eq_of_tiny hsut u v t
        · exact ih br hrest p hmem
  induction Q_up generalizing rep basis with
  | nil => simp [evalUpperForm]
  | cons q0 qr ih =>
    cases rep with
    | nil => cases basis <;> simp [checkS3Rep, evalUpperForm] at hrep ⊢
    | cons r0 rrest =>
      cases basis with
      | nil => simp [evalUpperForm]
      | cons b0 brest =>
        simp only [checkS3Rep, Bool.and_eq_true] at hrep
        rcases hrep with ⟨⟨⟨⟨⟨⟨hrep0, hr1⟩, hr2⟩, hsuv⟩, hsvt⟩, hsut⟩, hrest⟩
        have hbi : evalCheb3List b0 u v t =
            evalCheb3List r0 u v t + evalCheb3List r0 v t u + evalCheb3List r0 t u v +
            (sgn : ℝ) * (evalCheb3List r0 v u t + evalCheb3List r0 u t v + evalCheb3List r0 t v u) := by
          have h := evalCheb3List_eq_of_tiny hrep0 u v t
          rwa [evalCheb3List_symS3] at h
        have hbs : ∀ p ∈ (b0 :: brest),
            evalCheb3List p v t u = evalCheb3List p u v t ∧
            evalCheb3List p t u v = evalCheb3List p u v t ∧
            evalCheb3List p v u t = (sgn : ℝ) * evalCheb3List p u v t ∧
            evalCheb3List p u t v = (sgn : ℝ) * evalCheb3List p u v t ∧
            evalCheb3List p t v u = (sgn : ℝ) * evalCheb3List p u v t := by
          intro p hp
          rcases List.mem_cons.mp hp with rfl | hmem
          · refine ⟨?_, ?_, ?_, ?_, ?_⟩
            · simpa [evalCheb3List_rot1] using evalCheb3List_eq_of_tiny hr1 u v t
            · simpa [evalCheb3List_rot2] using evalCheb3List_eq_of_tiny hr2 u v t
            · simpa [evalCheb3List_swapUV, evalCheb3List_scale] using evalCheb3List_eq_of_tiny hsuv u v t
            · simpa [evalCheb3List_swapVT, evalCheb3List_scale] using evalCheb3List_eq_of_tiny hsvt u v t
            · simpa [evalCheb3List_swapUT, evalCheb3List_scale] using evalCheb3List_eq_of_tiny hsut u v t
          · exact hsym_all rrest brest hrest p hmem
        simp only [evalUpperForm]
        rw [hrow r0 b0 true q0 (b0 :: brest) hbi hbs, ih rrest brest hrest]; ring


theorem evalCheb3_nonneg_of_upper_direct
    (L Q_up : List (List Int)) (m_cols : ℕ)
    (basis : List (List (ℕ × ℕ × ℕ × Int))) (S : List (ℕ × ℕ × ℕ × Int))
    (hgram : checkGramUpperBand L Q_up = true)
    (hrow : checkRowLens L m_cols = true)
    (hQL : Q_up.length = L.length) (hLb : L.length = basis.length)
    (hcomp : ∀ u v t : ℝ, 8 * evalUpperForm Q_up basis basis u v t = evalCheb3List S u v t)
    (u v t : ℝ) : 0 ≤ evalCheb3List S u v t := by
  have hnn := evalUpperForm_nonneg_of_gramUpper L Q_up m_cols basis hgram hrow hQL hLb u v t
  linarith [hcomp u v t]

theorem evalCheb3_nonneg_of_upper_z2UV
    (sgn : Int) (hsgn : sgn * sgn = 1)
    (L Q_up : List (List Int)) (m_cols : ℕ)
    (rep basis : List (List (ℕ × ℕ × ℕ × Int))) (H S : List (ℕ × ℕ × ℕ × Int))
    (hgram : checkGramUpperBand L Q_up = true)
    (hrow : checkRowLens L m_cols = true)
    (hQL : Q_up.length = L.length) (hLb : L.length = basis.length)
    (hrep : checkZ2UVRep sgn rep basis = true)
    (hcomp : ∀ u v t : ℝ, 8 * evalUpperForm Q_up rep basis u v t = evalCheb3List H u v t)
    (hHdeg : checkListDeg13 H = true) (hSdeg : checkListDeg13 S = true)
    (hmatch : grid13AllZero
      (addG13Scaled (addG13Scaled (addG13Scaled grid13Zero H 1) (swapUVCheb3 H) 1) S (-2)) = true)
    (u v t : ℝ) : 0 ≤ evalCheb3List S u v t := by
  have hnn := evalUpperForm_nonneg_of_gramUpper L Q_up m_cols basis hgram hrow hQL hLb u v t
  have hlift := evalUpperForm_z2UV_lift sgn hsgn Q_up rep basis hrep u v t
  have hswap_deg : ∀ x ∈ swapUVCheb3 H, x.1 < 16 ∧ x.2.1 < 16 ∧ x.2.2.1 < 32 := by
    intro x hx
    rcases List.mem_map.mp hx with ⟨y, hy, rfl⟩
    have h1 := listDeg13_of_check H hHdeg y hy
    dsimp only; exact ⟨h1.2.1, h1.1, h1.2.2⟩
  have hz := evalGrid13_eq_zero_of_allZero _ hmatch u v t
  rw [evalGrid13_addScaled _ S (listDeg13_of_check S hSdeg),
      evalGrid13_addScaled _ (swapUVCheb3 H) hswap_deg,
      evalGrid13_addScaled _ H (listDeg13_of_check H hHdeg),
      evalGrid13_zero, evalCheb3List_swapUV] at hz
  have hc1 := hcomp u v t
  have hc2 := hcomp v u t
  simp only [Int.cast_neg, Int.cast_one, Int.cast_ofNat, one_mul, zero_add] at hz
  linarith

theorem evalCheb3_nonneg_of_upper_z2VT
    (sgn : Int) (hsgn : sgn * sgn = 1)
    (L Q_up : List (List Int)) (m_cols : ℕ)
    (rep basis : List (List (ℕ × ℕ × ℕ × Int))) (H S : List (ℕ × ℕ × ℕ × Int))
    (hgram : checkGramUpperBand L Q_up = true)
    (hrow : checkRowLens L m_cols = true)
    (hQL : Q_up.length = L.length) (hLb : L.length = basis.length)
    (hrep : checkZ2VTRep sgn rep basis = true)
    (hcomp : ∀ u v t : ℝ, 8 * evalUpperForm Q_up rep basis u v t = evalCheb3List H u v t)
    (hHdeg : checkListDeg32 H = true) (hSdeg : checkListDeg32 S = true)
    (hmatch : grid15AllZero
      (addG15Scaled (addG15Scaled (addG15Scaled grid15Zero H 1) (swapVTCheb3 H) 1) S (-2)) = true)
    (u v t : ℝ) : 0 ≤ evalCheb3List S u v t := by
  have hnn := evalUpperForm_nonneg_of_gramUpper L Q_up m_cols basis hgram hrow hQL hLb u v t
  have hlift := evalUpperForm_z2VT_lift sgn hsgn Q_up rep basis hrep u v t
  have hswap_deg : ∀ x ∈ swapVTCheb3 H, x.1 < 32 ∧ x.2.1 < 32 ∧ x.2.2.1 < 32 := by
    intro x hx
    rcases List.mem_map.mp hx with ⟨y, hy, rfl⟩
    have h1 := listDeg32_of_check H hHdeg y hy
    dsimp only; exact ⟨h1.1, h1.2.2, h1.2.1⟩
  have hz := evalGrid15_eq_zero_of_allZero _ hmatch u v t
  rw [evalGrid15_addScaled _ S (listDeg32_of_check S hSdeg),
      evalGrid15_addScaled _ (swapVTCheb3 H) hswap_deg,
      evalGrid15_addScaled _ H (listDeg32_of_check H hHdeg),
      evalGrid15_zero, evalCheb3List_swapVT] at hz
  have hc1 := hcomp u v t
  have hc2 := hcomp u t v
  simp only [Int.cast_neg, Int.cast_one, Int.cast_ofNat, one_mul, zero_add] at hz
  linarith

theorem evalCheb3_nonneg_of_upper_s3
    (sgn : Int) (hsgn : sgn * sgn = 1)
    (L Q_up : List (List Int)) (m_cols : ℕ)
    (rep basis : List (List (ℕ × ℕ × ℕ × Int))) (H S : List (ℕ × ℕ × ℕ × Int))
    (hgram : checkGramUpperBand L Q_up = true)
    (hrow : checkRowLens L m_cols = true)
    (hQL : Q_up.length = L.length) (hLb : L.length = basis.length)
    (hrep : checkS3Rep sgn rep basis = true)
    (hcomp : ∀ u v t : ℝ, 8 * evalUpperForm Q_up rep basis u v t = evalCheb3List H u v t)
    (hHdeg : checkListDeg32 H = true) (hSdeg : checkListDeg32 S = true)
    (hmatch : grid15AllZero (addG15Scaled (addG15Scaled grid15Zero (symS3Cheb3 1 H) 1) S (-1)) = true)
    (u v t : ℝ) : 0 ≤ evalCheb3List S u v t := by
  have hnn := evalUpperForm_nonneg_of_gramUpper L Q_up m_cols basis hgram hrow hQL hLb u v t
  have hlift := evalUpperForm_s3_lift sgn hsgn Q_up rep basis hrep u v t
  have hsym_deg : ∀ x ∈ symS3Cheb3 1 H, x.1 < 32 ∧ x.2.1 < 32 ∧ x.2.2.1 < 32 := by
    intro x hx
    unfold symS3Cheb3 at hx
    simp only [List.mem_append, List.mem_map, rot1Cheb3, rot2Cheb3, scaleCheb3, swapUVCheb3,
      swapVTCheb3, swapUTCheb3] at hx
    rcases hx with (((h1 | ⟨y, hy, rfl⟩) | ⟨y, hy, rfl⟩) | ⟨z, ((⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩) | ⟨y, hy, rfl⟩), rfl⟩)
    · exact listDeg32_of_check H hHdeg x h1
    · have := listDeg32_of_check H hHdeg y hy; dsimp only; exact ⟨this.2.2, this.1, this.2.1⟩
    · have := listDeg32_of_check H hHdeg y hy; dsimp only; exact ⟨this.2.1, this.2.2, this.1⟩
    · have := listDeg32_of_check H hHdeg y hy; dsimp only; exact ⟨this.2.1, this.1, this.2.2⟩
    · have := listDeg32_of_check H hHdeg y hy; dsimp only; exact ⟨this.1, this.2.2, this.2.1⟩
    · have := listDeg32_of_check H hHdeg y hy; dsimp only; exact ⟨this.2.2, this.2.1, this.1⟩
  have hz := evalGrid15_eq_zero_of_allZero _ hmatch u v t
  rw [evalGrid15_addScaled _ S (listDeg32_of_check S hSdeg),
      evalGrid15_addScaled _ (symS3Cheb3 1 H) hsym_deg,
      evalGrid15_zero, evalCheb3List_symS3] at hz
  have hc1 := hcomp u v t
  have hc2 := hcomp v t u
  have hc3 := hcomp t u v
  have hc4 := hcomp v u t
  have hc5 := hcomp u t v
  have hc6 := hcomp t v u
  simp only [Int.cast_neg, Int.cast_one, one_mul, zero_add] at hz
  linarith

def accumG13List (xs : List (List (ℕ × ℕ × ℕ × Int))) (g : Grid13) : Grid13 :=
  match xs with
  | [] => g
  | p :: rest => accumG13List rest (addG13Scaled g p 1)

def checkListListDeg13 (xs : List (List (ℕ × ℕ × ℕ × Int))) : Bool :=
  xs.all checkListDeg13

def evalCheb3ListSum (xs : List (List (ℕ × ℕ × ℕ × Int))) (u v t : ℝ) : ℝ :=
  match xs with
  | [] => 0
  | p :: rest => evalCheb3List p u v t + evalCheb3ListSum rest u v t

theorem evalGrid13_accumList (xs : List (List (ℕ × ℕ × ℕ × Int)))
    (hdeg : checkListListDeg13 xs = true) (g : Grid13) (u v t : ℝ) :
    evalGrid13 (accumG13List xs g) u v t = evalGrid13 g u v t + evalCheb3ListSum xs u v t := by
  induction xs generalizing g with
  | nil => simp [accumG13List, evalCheb3ListSum]
  | cons p rest ih =>
    unfold checkListListDeg13 at hdeg
    simp only [List.all_cons, Bool.and_eq_true] at hdeg
    simp only [accumG13List, evalCheb3ListSum]
    rw [ih hdeg.2, evalGrid13_addScaled _ p (listDeg13_of_check p hdeg.1)]
    simp only [Int.cast_one, one_mul]; ring

theorem evalCheb3_listSum_eq_g13 (xs : List (List (ℕ × ℕ × ℕ × Int))) (H : List (ℕ × ℕ × ℕ × Int))
    (hxs : checkListListDeg13 xs = true) (hH : checkListDeg13 H = true)
    (hzero : grid13AllZero (addG13Scaled (accumG13List xs grid13Zero) H (-1)) = true)
    (u v t : ℝ) :
    evalCheb3ListSum xs u v t = evalCheb3List H u v t := by
  have hz := evalGrid13_eq_zero_of_allZero _ hzero u v t
  rw [evalGrid13_addScaled _ H (listDeg13_of_check H hH),
      evalGrid13_accumList xs hxs, evalGrid13_zero] at hz
  simp only [Int.cast_neg, Int.cast_one, zero_add] at hz
  linarith

def accumG15List (xs : List (List (ℕ × ℕ × ℕ × Int))) (g : Grid15) : Grid15 :=
  match xs with
  | [] => g
  | p :: rest => accumG15List rest (addG15Scaled g p 1)

def checkListListDeg32 (xs : List (List (ℕ × ℕ × ℕ × Int))) : Bool :=
  xs.all checkListDeg32

theorem evalGrid15_accumList (xs : List (List (ℕ × ℕ × ℕ × Int)))
    (hdeg : checkListListDeg32 xs = true) (g : Grid15) (u v t : ℝ) :
    evalGrid15 (accumG15List xs g) u v t = evalGrid15 g u v t + evalCheb3ListSum xs u v t := by
  induction xs generalizing g with
  | nil => simp [accumG15List, evalCheb3ListSum]
  | cons p rest ih =>
    unfold checkListListDeg32 at hdeg
    simp only [List.all_cons, Bool.and_eq_true] at hdeg
    simp only [accumG15List, evalCheb3ListSum]
    rw [ih hdeg.2, evalGrid15_addScaled _ p (listDeg32_of_check p hdeg.1)]
    simp only [Int.cast_one, one_mul]; ring

theorem evalCheb3_listSum_eq_g15 (xs : List (List (ℕ × ℕ × ℕ × Int))) (H : List (ℕ × ℕ × ℕ × Int))
    (hxs : checkListListDeg32 xs = true) (hH : checkListDeg32 H = true)
    (hzero : grid15AllZero (addG15Scaled (accumG15List xs grid15Zero) H (-1)) = true)
    (u v t : ℝ) :
    evalCheb3ListSum xs u v t = evalCheb3List H u v t := by
  have hz := evalGrid15_eq_zero_of_allZero _ hzero u v t
  rw [evalGrid15_addScaled _ H (listDeg32_of_check H hH),
      evalGrid15_accumList xs hxs, evalGrid15_zero] at hz
  simp only [Int.cast_neg, Int.cast_one, zero_add] at hz
  linarith

end SpherePacking4DC36a
