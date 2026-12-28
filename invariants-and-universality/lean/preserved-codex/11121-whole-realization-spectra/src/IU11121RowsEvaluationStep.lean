import IU11121RowsNameMatching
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


open IU16410.CohenRealization
variable {O : Forcing.Order V.toSets} {M₀ : Presentation O} {G₀ : Set V.obj}
variable {ι : V.obj → W.obj}

variable {H₁ T₁ E₁ : W.obj}

theorem evaluation_step (P : Presentation O) (g₀ : Generic O G₀)
    (bc : BaseChange V W ι) (inside : ContainsFilter V W ι G₀ H₁)
    (tr : V.isTrans T) (mb : V.mem b T)
    (ih : ∀ x p, V.atPair a x p → ∀ y, V.mem y T →
      (g₀.name x = g₀.name y ↔ evaluate W H₁ (ι x) = evaluate W H₁ (ι y))) :
    g₀.name a = g₀.name b ↔ evaluate W H₁ (ι a) = evaluate W H₁ (ι b) := by
  constructor
  · intro eq
    apply W.laws.ext
    intro z
    rw [evaluated_members bc inside,evaluated_members bc inside]
    constructor
    · rintro ⟨x,p,mp,k,rfl⟩
      have h : g₀.mem (g₀.name x) (g₀.name a) := (g₀.members _ _).mpr ⟨x,p,mp,k,rfl⟩
      rw [eq] at h
      obtain ⟨y,q,mq,f,e⟩ := (g₀.members _ _).mp h
      exact ⟨_,_,mq,f,((ih _ _ k _ (trans_child tr mb f)).mp e.symm).symm⟩
    rintro ⟨y,q,mq,f,rfl⟩
    have h : g₀.mem (g₀.name y) (g₀.name b) := (g₀.members _ _).mpr ⟨y,q,mq,f,rfl⟩
    rw [← eq] at h
    obtain ⟨x,p,mp,k,e⟩ := (g₀.members _ _).mp h
    exact ⟨_,_,mp,k,(ih _ _ k _ (trans_child tr mb f)).mp e⟩
  intro eq
  apply (extension P g₀).laws.ext
  change ∀ z : g₀.Domain, g₀.mem z (g₀.name a) ↔ g₀.mem z (g₀.name b)
  intro z
  rw [g₀.members,g₀.members]
  constructor
  · rintro ⟨x,p,mp,k,rfl⟩
    have h := (evaluated_members bc inside a (evaluate W H₁ (ι x))).mpr ⟨_,_,mp,k,rfl⟩
    rw [eq] at h
    obtain ⟨y,q,mq,f,e⟩ := (evaluated_members bc inside _ _).mp h
    exact ⟨_,_,mq,f,((ih _ _ k _ (trans_child tr mb f)).mpr e.symm).symm⟩
  rintro ⟨y,q,mq,f,rfl⟩
  have h := (evaluated_members bc inside b (evaluate W H₁ (ι y))).mpr ⟨_,_,mq,f,rfl⟩
  rw [← eq] at h
  obtain ⟨x,p,mp,k,e⟩ := (evaluated_members bc inside _ _).mp h
  exact ⟨_,_,mp,k,(ih _ _ k _ (trans_child tr mb f)).mpr e⟩

def Mismatch (W : ZFCModel.{0}) (H T E x : W.obj) :=
  ∃ y u v, W.mem y T ∧ Valued W H x u ∧ Valued W H y v ∧ ¬ (W.atPair E x y ↔ u = v)

theorem dMismatch (W : ZFCModel.{0}) (h t e x : ℕ) :
    W.D (fun s => Mismatch W (s h) (s t) (s e) (s x)) := by
  unfold Mismatch
  apply D.some
  apply D.some
  apply D.some
  exact (D.atom W 2 (t+3)).both ((dValued W (h+3) (x+3) 1).both
    ((dValued W (h+3) 2 0).both (((D.atPair W (e+3) (x+3) 2).iff (D.equal W 1 0)).neg)))

end
end IU11121.Spectra.FreshRows
