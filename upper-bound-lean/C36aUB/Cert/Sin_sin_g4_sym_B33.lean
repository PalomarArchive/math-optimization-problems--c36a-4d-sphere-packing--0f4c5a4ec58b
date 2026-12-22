module

public import C36aUB.Cert.Sin_sin_g4_sym_Data
import C36aUB.Cert.Sin_sin_g1_sym_B25

@[expose] public section

namespace SpherePacking4DC36a.Cert

def sin_g4_sym_Q_b33_r0 : List Int := [2584331469339766992901635, -874666269825869511582998]
def sin_g4_sym_Q_b33_r1 : List Int := [1559820322449176207833343]
def sin_g4_sym_Q_b33 : List (List Int) := [sin_g4_sym_Q_b33_r0, sin_g4_sym_Q_b33_r1]
def sin_g4_sym_H_b33 : List (ℕ × ℕ × ℕ × Int) := [
  (0, 0, 0, 4144151791788943200734978), (0, 0, 1, -1749332539651739023165996), (0, 0, 8, 2584331469339766992901635), (0, 0, 9, -1749332539651739023165996), (0, 0, 10, 1559820322449176207833343), (0, 12, 0, 4144151791788943200734978), (0, 12, 1, -1749332539651739023165996),
  (0, 12, 8, 2584331469339766992901635), (0, 12, 9, -1749332539651739023165996), (0, 12, 10, 1559820322449176207833343), (12, 0, 0, 4144151791788943200734978), (12, 0, 1, -1749332539651739023165996), (12, 0, 8, 2584331469339766992901635), (12, 0, 9, -1749332539651739023165996),
  (12, 0, 10, 1559820322449176207833343), (12, 12, 0, 4144151791788943200734978), (12, 12, 1, -1749332539651739023165996), (12, 12, 8, 2584331469339766992901635), (12, 12, 9, -1749332539651739023165996), (12, 12, 10, 1559820322449176207833343)
]
theorem sin_g4_sym_hgram_b33 : checkGramUpperBand sin_g4_sym_L_t33 sin_g4_sym_Q_b33 = true := by decide +kernel
theorem sin_g4_sym_hcomp_b33 (u v t : ℝ) : 8 * evalUpperForm sin_g4_sym_Q_b33 sin_g4_sym_r_b33 sin_g4_sym_b_t33 u v t = evalCheb3List sin_g4_sym_H_b33 u v t :=
  eval_upper_band_compress_g13 sin_g4_sym_Q_b33 sin_g4_sym_r_b33 sin_g4_sym_b_t33 sin_g4_sym_H_b33
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) u v t

end SpherePacking4DC36a.Cert
