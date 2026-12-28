import IU11121RowsSupremum
set_option maxHeartbeats 15000000
set_option maxRecDepth 5500
open IU16410 IU16410.ZFCModel
namespace IU11121.Spectra.FreshRows
open IU11121.ProductSpace IU11121.Extension IU11121.Forcing
open IU11121.Spectra.Recursive.Fresh
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h z o m : V.obj}
variable {S T U A B C D E F I J K L X Y Z Q μ ν ρ : V.obj}
variable {W W' : ZFCModel.{0}} {R : RandomOver V W k} {R' : RandomOver V W' l}
variable {α β γ δ M : N V}

open IU11121.Spectra.Recursive
variable {A₁ B₁ C₁ x₁ y₁ v₁ : W.obj}
  {A₂ B₂ C₂ x₂ y₂ v₂ G₂ : W'.obj}


theorem amount_gap {x y : Amount V} (le : x ≤ y) : ∃ a, x+a=y := by
  obtain ⟨C,cc⟩ := all_cuts V
  obtain ⟨S,cs⟩ := V.cut C (push x.val (push y.val (V.env C)))
    (fun s => ∃ z, V.mem z (s 3) ∧ Add V.toSets (s 1) (s 0) z ∧ V.sub z (s 2))
    (by apply D.some;apply D.both;apply D.atom;apply D.both;exact dAdd V 2 1 0;sets16410)
  have codes : Codes V S (fun t => x+t ≤ y) := by
    intro z
    rw [cs]
    constructor
    · rintro ⟨m,t,mt,ad,k⟩
      let a : Amount V := ⟨_,(cc z).mp m⟩
      let d : Amount V := ⟨_,(cc t).mp mt⟩
      refine ⟨a,rfl,?_⟩
      change x+a ≤ y
      rw [(amount_read x a d).mp ad]
      exact k
    rintro ⟨a,rfl,h⟩
    exact ⟨(cc _).mpr a.cut,_,(cc _).mpr (x+a).cut,amount_sum x a,h⟩
  obtain ⟨a,bnd,read⟩ := amount_sup codes y fun t k =>
    (le_add_of_nonneg_left (amount_nonneg _)).trans k
  have k := add_sup (P := fun t => x+t ≤ y) (x := x) (y := y)
    ⟨0,by simpa using le⟩ read (fun _ h => h)
  refine ⟨a,k.eq_or_lt.resolve_right fun lt => ?_⟩
  obtain ⟨d,pd,h⟩ := amount_approx lt
  rw [add_assoc] at h
  exact (lt_add_of_pos_right a pd).not_ge (bnd _ h)

theorem amount_inf {P : Amount V → Prop} (codes : Codes V S P) (ne : ∃ y, P y) :
    ∃ a : Amount V, (∀ x, P x → a ≤ x) ∧ (∀ z, (∀ x, P x → z ≤ x) → z ≤ a) := by
  obtain ⟨C,cc⟩ := all_cuts V
  obtain ⟨B,cb⟩ := V.cut C (V.env S)
    (fun s => ∀ x, V.mem x (s 1) → V.sub (s 0) x) (by sets16410)
  have k : Codes V B (fun z => ∀ x, P x → z ≤ x) := by
    intro z
    rw [cb]
    constructor
    · rintro ⟨m,h⟩
      exact ⟨⟨z,(cc z).mp m⟩,rfl,fun x p => h _ ((codes _).mpr ⟨x,rfl,p⟩)⟩
    rintro ⟨t,rfl,h⟩
    refine ⟨(cc _).mpr t.cut,fun x m => ?_⟩
    obtain ⟨r,rfl,pr⟩ := (codes x).mp m
    exact h r pr
  obtain ⟨x,px⟩ := ne
  obtain ⟨a,bnd,read⟩ := amount_sup k x fun _ h => h _ px
  refine ⟨a,?_,bnd⟩
  intro y py q m
  obtain ⟨_,h,mt⟩ := read _ m
  exact h y py q mt

theorem amount_inf_add {P : Amount V → Prop} {x z a : Amount V}
    (least : ∀ t, (∀ y, P y → t ≤ y) → t ≤ a) (bound : ∀ y, P y → z ≤ x+y) :
    z ≤ x+a := by
  rcases le_total z x with k|k
  · exact k.trans (le_add_of_nonneg_right (amount_nonneg _))
  obtain ⟨t,rfl⟩ := amount_gap k
  exact add_le_add_right (least t fun _ h => le_of_add_le_add_left (bound _ h)) _

end
end IU11121.Spectra.FreshRows
