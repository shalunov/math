import IU11121RowsDigitFrequency
set_option maxHeartbeats 15000000
set_option maxRecDepth 5500
open IU16410 IU16410.ZFCModel
namespace IU11121.Spectra.FreshRows
open IU11121.ProductSpace IU11121.Extension IU11121.Forcing
open IU11121.Spectra.Recursive.Fresh
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h z o m : V.obj}
variable {S T U A B C D E F G H I J K L X Y Z Q μ ν ρ : V.obj}
variable {W W' : ZFCModel.{0}} {R : RandomOver V W k} {R' : RandomOver V W' l}
variable {α β γ δ M : IU11121.ProductSpace.N V}

open IU11121.Spectra.Recursive
variable {A₁ B₁ C₁ x₁ y₁ v₁ : W.obj}
  {A₂ B₂ C₂ x₂ y₂ v₂ G₂ : W'.obj}


open IU11121.InternalTree
local notation "Iℕ" => IU11121.ProductSpace.N
variable {κ : Measured.Kind} {N Φ P : V.obj}
variable {π τ σ : V.obj}
variable {R : V.obj} {side : Bool}

variable {a₀ b₀ c₀ : V.obj → Iℕ V}

def DigitBox (V : ZFCModel.{0}) (N a e f X : V.obj) :=
  ∀ x, V.mem x X ↔ V.Map x a V.omega ∧
    (∀ j, V.mem j a → V.mem (V.app x j) (V.app N j)) ∧
    ∀ j, V.mem j e → V.app x j = V.app f j

theorem digit_box (std : StandardApp V) (sc : Scale V.toSets Φ N)
    {a : Iℕ V} (e f : V.obj) :
    ∃ X, DigitBox V N a.val e f X ∧ FiniteSet V X := by
  obtain ⟨n,mn,en⟩ := restrict_map sc.2.1 (V.omega_ord.1 _ a.num)
  obtain ⟨b,bd⟩ := numeric_image_bound a.finite mn
  obtain ⟨Y,all⟩ := V.map_space a.val b.val
  obtain ⟨X,rd⟩ := V.cut Y (push N (push a.val (push e (V.env f))))
    (fun z => (∀ j, V.mem j (z 2) → V.mem (V.app (z 0) j) (V.app (z 1) j)) ∧
      ∀ j, V.mem j (z 3) → V.app (z 0) j = V.app (z 4) j) (by solveTree11121 std)
  refine ⟨X,?_,fin_sub (function_finite b.finite a.num all)
    (fun _ m => ((rd _).mp m).1)⟩
  intro x
  rw [rd,all]
  constructor
  · rintro ⟨mx,h⟩
    exact ⟨⟨mx.1,fun _ m => ⟨V.omega_ord.1 _ b.num _ (mx.2 _ m).1,(mx.2 _ m).2⟩⟩,h⟩
  rintro ⟨mx,range,read⟩
  refine ⟨⟨mx.1,fun j mj => ⟨?_,(mx.2 _ mj).2⟩⟩,range,read⟩
  exact (ord_mem V.omega_ord b.num).1 _ (bd _ mj) _ ((en _ mj).symm ▸ range _ mj)

theorem variable_digit (std : StandardApp V) (sc : Scale V.toSets Φ N)
    (box : DigitBox V N a e f X) (ea : V.sub e a)
    (ka : V.mem k a) (mk : V.mem k V.omega) (ke : ¬ V.mem k e) :
    VariableDigit V X (V.app N k) k := by
  refine ⟨fun _ m => ((box _).mp m).2.1 _ ka,?_,
    fun _ _ m n eq => V.map_ext ((box _).mp m).1 ((box _).mp n).1 (fun _ _ => eq _)⟩
  intro x mx i mi
  obtain ⟨ma,rg,fixed⟩ := (box _).mp mx
  obtain ⟨R,rr⟩ := V.relate a V.omega (push k (push i (V.env x)))
    (fun z => (z 0 = z 2 → z 1 = z 3) ∧ (z 0 ≠ z 2 → V.atPair (z 4) (z 0) (z 1)))
    (by sets16410)
  obtain ⟨y,my,ev⟩ := select rr (by
    intro j mj
    by_cases jk : j = k
    · exact ⟨i,V.omega_ord.1 _ (sc.2.1.2 _ mk).1 _ mi,fun _ => rfl,fun no => (no jk).elim⟩
    exact ⟨_,(ma.2 _ mj).1,fun h => (jk h).elim,fun _ => (ma.2 _ mj).2⟩)
  have yk : V.app y k = i := (ev _ ka).1 rfl
  have ex (j) (mj : V.mem j a) (ne : j ≠ k) : V.app x j = V.app y j :=
    map_at ma ((ev _ mj).2 ne)
  refine ⟨y,(box _).mpr ⟨my,?_,?_⟩,yk,?_⟩
  · intro j mj
    by_cases jk : j = k
    · rw [jk,yk];exact mi
    rw [← ex _ mj jk];exact rg _ mj
  · intro j mj
    rw [← ex _ (ea _ mj) (fun e => ke (e ▸ mj))]
    exact fixed _ mj
  intro j ne
  by_cases mj : V.mem j a
  · exact ex _ mj ne
  exact (std x j (fun h => mj (pair_domain ma h.choose_spec.1).1)).trans
    (std y j (fun h => mj (pair_domain my h.choose_spec.1).1)).symm

end
end IU11121.Spectra.FreshRows
