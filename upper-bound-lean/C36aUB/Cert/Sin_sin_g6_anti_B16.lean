module

public import C36aUB.Cert.Sin_sin_g6_anti_Data
import C36aUB.Cert.Sin_sin_g0_sym_B38

@[expose] public section

namespace SpherePacking4DC36a.Cert

def sin_g6_anti_Q_b16_r0 : List Int := [12546575927043460790546581]
def sin_g6_anti_Q_b16 : List (List Int) := [sin_g6_anti_Q_b16_r0]
def sin_g6_anti_H_b16 : List (ℕ × ℕ × ℕ × Int) := [
  (0, 0, 0, 25093151854086921581093162), (0, 0, 10, 25093151854086921581093162), (0, 10, 0, 25093151854086921581093162), (0, 10, 10, 25093151854086921581093162), (1, 1, 0, -25093151854086921581093162), (1, 1, 10, -25093151854086921581093162), (1, 9, 0, -25093151854086921581093162),
  (1, 9, 10, -25093151854086921581093162), (8, 0, 0, 25093151854086921581093162), (8, 0, 10, 25093151854086921581093162), (8, 10, 0, 25093151854086921581093162), (8, 10, 10, 25093151854086921581093162), (9, 1, 0, -25093151854086921581093162), (9, 1, 10, -25093151854086921581093162),
  (9, 9, 0, -25093151854086921581093162), (9, 9, 10, -25093151854086921581093162)
]
theorem sin_g6_anti_hgram_b16 : checkGramUpperBand sin_g6_anti_L_t16 sin_g6_anti_Q_b16 = true := by decide +kernel
theorem sin_g6_anti_hcomp_b16 (u v t : ℝ) : 8 * evalUpperForm sin_g6_anti_Q_b16 sin_g6_anti_r_b16 sin_g6_anti_b_t16 u v t = evalCheb3List sin_g6_anti_H_b16 u v t :=
  eval_upper_band_compress_g13 sin_g6_anti_Q_b16 sin_g6_anti_r_b16 sin_g6_anti_b_t16 sin_g6_anti_H_b16
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) u v t

end SpherePacking4DC36a.Cert
