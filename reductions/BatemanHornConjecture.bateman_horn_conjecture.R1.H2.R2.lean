import OMAReductions.R_BatemanHornConjecture_bateman_horn_conjecture_R1

-- Reduction BatemanHornConjecture.bateman_horn_conjecture.R1.H2.R2 of step BatemanHornConjecture.bateman_horn_conjecture.R1.H2
-- Credit: @StefanSpengler

/-!
# Landau's convergence theorem from an Abel limit

The step asks for the convergence of `∑ (ω_f(p) - 1) / p` over the primes in increasing order,
for an irreducible `f` of degree at least two. The usual proof goes through the prime ideal
theorem. This file replaces it by a weaker input: only the behaviour of the Dirichlet series
`∑ (ω_f(p) - 1) / p ^ s` as the real number `s` decreases to `1`. That behaviour follows from
the simple pole of the Dedekind zeta function at `1` (the class number formula, which Mathlib
has); no zero-free region, no continuation past `1`, no Chebotarev.

The three hypotheses:

* `H1` (Chebyshev, Mertens): the sum of `log p / p` over the primes in `(x, y]` is at most
  `C * (log (y / x) + 1)`. It follows from `θ(x) ≤ log 4 * x` by doubling blocks.
* `H2` (a Tauberian theorem for prime series): if `c` is bounded on the primes, the bound of
  `H1` holds, and `∑ c(p) / p ^ s` tends to `L` as `s` decreases to `1`, then `∑ c(p) / p`
  over the primes in increasing order converges to `L`. The bound makes the sums over the
  primes up to `x` slowly oscillating in `log x`, and Karamata's argument with Weierstrass
  approximation finishes. This is a Littlewood-type statement: the coefficients are of the
  critical size, so the cheap Tauber argument does not apply.
* `H3` (the Abel limit): for irreducible `f` of degree at least two, the series
  `∑ (ω_f(p) - 1) / p ^ s` has a finite limit as `s` decreases to `1`. With `K = ℚ[x]/(f)`,
  the Euler product of `ζ_K` for real `s > 1` and the Kummer-Dedekind correspondence (for all
  but finitely many `p`, the roots of `f` modulo `p` are the primes of `K` of norm `p`) show
  that the series differs from `log ((s - 1) ζ_K(s)) - log ((s - 1) ζ(s))` by a function with a
  limit at `1`.

`main` is the gluing: `|ω_f(p) - 1| ≤ deg f`, so `H2` applies with the constant of `H1` and the
limit of `H3`.
-/

namespace OMA.R_BatemanHornConjecture_bateman_horn_conjecture_R1_H2_R2

open Polynomial Filter BatemanHornConjecture
open scoped Topology

/-- Chebyshev-Mertens bound on intervals: the sum of `log p / p` over the primes `p` with
`x < p ≤ y` is at most `C * (log (y / x) + 1)`. -/
def H1 : Prop :=
  ∃ C : ℝ, ∀ x y : ℝ, 1 ≤ x → x ≤ y →
    ∑ p ∈ (Finset.Ioc ⌊x⌋₊ ⌊y⌋₊).filter Nat.Prime, Real.log p / p
      ≤ C * (Real.log (y / x) + 1)

/-- A Tauberian theorem for series over the primes with bounded coefficients: given the interval
bound, an Abel limit `L` at `s = 1` forces the series `∑ c(p) / p`, summed over the primes in
increasing order, to converge to `L`. -/
def H2 : Prop :=
  ∀ (c : ℕ → ℝ) (M L C : ℝ), (∀ p : ℕ, p.Prime → |c p| ≤ M) →
    (∀ x y : ℝ, 1 ≤ x → x ≤ y →
      ∑ p ∈ (Finset.Ioc ⌊x⌋₊ ⌊y⌋₊).filter Nat.Prime, Real.log p / p
        ≤ C * (Real.log (y / x) + 1)) →
    Tendsto (fun s : ℝ => ∑' p : Nat.Primes, c p / (p : ℝ) ^ s) (𝓝[>] 1) (𝓝 L) →
    Tendsto (fun N : ℕ => ∑ p ∈ Nat.primesBelow N, c p / p) atTop (𝓝 L)

/-- The Abel limit: for irreducible `f` of degree at least two, the Dirichlet series of
`ω_f(p) - 1` over the primes has a finite limit as the real variable decreases to `1`. -/
def H3 : Prop :=
  ∀ f : ℤ[X], BunyakovskyCondition f → 2 ≤ f.natDegree →
    ∃ L : ℝ, Tendsto (fun s : ℝ => ∑' p : Nat.Primes, ((OmegaP {f} p : ℝ) - 1) / (p : ℝ) ^ s)
      (𝓝[>] 1) (𝓝 L)

/-- For one polynomial, the number of roots modulo a prime is at most the degree. -/
lemma omega_le_natDegree {f : ℤ[X]} (hf : BunyakovskyCondition f) (p : ℕ) (hp : p.Prime) :
    OmegaP {f} p ≤ f.natDegree := by
  have h := OMA.R_BatemanHornConjecture_bateman_horn_conjecture_R1.omega_le_sum_natDegree {f}
    (fun g hg => by rw [Finset.mem_singleton] at hg; rw [hg]; exact hf) p hp
  simpa using h

/-- The coefficients `ω_f(p) - 1` are bounded by the degree in absolute value. -/
lemma abs_omega_sub_one_le {f : ℤ[X]} (hf : BunyakovskyCondition f) (hdeg : 2 ≤ f.natDegree)
    (p : ℕ) (hp : p.Prime) : |(OmegaP {f} p : ℝ) - 1| ≤ (f.natDegree : ℝ) := by
  have h0 : (0 : ℝ) ≤ (OmegaP {f} p : ℝ) := Nat.cast_nonneg _
  have h1 : (OmegaP {f} p : ℝ) ≤ (f.natDegree : ℝ) := Nat.cast_le.mpr (omega_le_natDegree hf p hp)
  have h2 : (2 : ℝ) ≤ (f.natDegree : ℝ) := by exact_mod_cast hdeg
  rw [abs_le]
  constructor <;> linarith

theorem main : H1 → H2 → H3 → OMA.R_BatemanHornConjecture_bateman_horn_conjecture_R1.H2 := by
  intro h1 h2 h3 f hf hdeg
  obtain ⟨C, hC⟩ := h1
  obtain ⟨L, hL⟩ := h3 f hf hdeg
  exact ⟨L, h2 (fun p => (OmegaP {f} p : ℝ) - 1) (f.natDegree : ℝ) L C
    (abs_omega_sub_one_le hf hdeg) hC hL⟩

end OMA.R_BatemanHornConjecture_bateman_horn_conjecture_R1_H2_R2
