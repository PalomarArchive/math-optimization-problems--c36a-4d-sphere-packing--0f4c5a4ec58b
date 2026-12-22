module

public import C36aUB.Cert.Sin_sin_g3_anti_Data
import C36aUB.Cert.Sin_sin_g2_sym_B25

@[expose] public section

namespace SpherePacking4DC36a.Cert

def sin_g3_anti_Q_b17_r0 : List Int := [22142609001020086455118184]
def sin_g3_anti_Q_b17 : List (List Int) := [sin_g3_anti_Q_b17_r0]
def sin_g3_anti_H_b17 : List (ℕ × ℕ × ℕ × Int) := [
  (0, 0, 0, 44285218002040172910236368), (0, 0, 12, 44285218002040172910236368), (0, 10, 0, 44285218002040172910236368), (0, 10, 12, 44285218002040172910236368), (1, 1, 0, -44285218002040172910236368), (1, 1, 12, -44285218002040172910236368), (1, 9, 0, -44285218002040172910236368),
  (1, 9, 12, -44285218002040172910236368), (8, 0, 0, 44285218002040172910236368), (8, 0, 12, 44285218002040172910236368), (8, 10, 0, 44285218002040172910236368), (8, 10, 12, 44285218002040172910236368), (9, 1, 0, -44285218002040172910236368), (9, 1, 12, -44285218002040172910236368),
  (9, 9, 0, -44285218002040172910236368), (9, 9, 12, -44285218002040172910236368)
]
theorem sin_g3_anti_hgram_b17 : checkGramUpperBand sin_g3_anti_L_t17 sin_g3_anti_Q_b17 = true := by decide +kernel
theorem sin_g3_anti_hcomp_b17 (u v t : ℝ) : 8 * evalUpperForm sin_g3_anti_Q_b17 sin_g3_anti_r_b17 sin_g3_anti_b_t17 u v t = evalCheb3List sin_g3_anti_H_b17 u v t :=
  eval_upper_band_compress_g13 sin_g3_anti_Q_b17 sin_g3_anti_r_b17 sin_g3_anti_b_t17 sin_g3_anti_H_b17
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) u v t

end SpherePacking4DC36a.Cert
