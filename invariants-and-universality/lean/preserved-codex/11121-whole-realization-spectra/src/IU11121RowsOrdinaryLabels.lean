import IU11121RowsManySurvive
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

def HalfLabels (V : ZFCModel.{0}) (κ : Measured.Kind) (N T h J L : V.obj) :=
  FiniteSet V J ∧ ∀ x, V.mem x T → Node V.toSets κ N x h →
    V.sub (V.app L x) J ∧ number V J ≤ 2 * number V (V.app L x)

theorem plain_labels (std : StandardApp V) (sc : Scale V.toSets Φ N) {h : Iℕ V} (labels : HalfLabels V κ N T h.val J L) :
    ∃ B, MeanSystem V κ N T B J h 1 ∧ ∀ k j x, V.mem k V.omega → V.mem j J → V.mem x T →
      Node V.toSets κ N x h.val → ¬ V.mem j (V.app L x) → V.mem x (V.app (V.app B k) j) := by
  obtain ⟨R,rr⟩ := V.relate J (V.power T) (push T (push N (push h.val (V.env L))))
    (fun z => ∀ x, V.mem x (z 1) ↔ V.mem x (z 2) ∧ Node V.toSets κ (z 3) x (z 4) ∧
        ¬V.mem (z 0) (V.app (z 5) x))
    (by solveTree11121 std)
  obtain ⟨C,_,ev⟩ := select rr (by
    intro j _
    obtain ⟨S,rd⟩ := V.cut T (push N (push h.val (push j (V.env L))))
      (fun z => Node V.toSets κ (z 1) (z 0) (z 2) ∧ ¬V.mem (z 3) (V.app (z 4) (z 0)))
      (by solveTree11121 std)
    exact ⟨S,(V.laws.power_spec _ _).mpr (fun _ m => ((rd _).mp m).1),rd⟩)
  obtain ⟨S,rs⟩ := V.relate V.omega (V.singleton C) (V.env C)
    (fun z => z 1 = z 2) (by sets16410)
  obtain ⟨B,_,val⟩ := select rs (fun _ _ => ⟨C,(singleton_iff V.laws _ _).mpr rfl,rfl⟩)
  have entry (k j x) (mk : V.mem k V.omega) (mj : V.mem j J) :
      V.mem x (V.app (V.app B k) j) ↔ V.mem x T ∧ Node V.toSets κ N x h.val ∧
        ¬V.mem j (V.app L x) := by
    rw [show V.app B k = C from val k mk]
    exact ev j mj x
  refine ⟨B,⟨labels.1,?_,?_⟩,fun _ _ _ mk mj mx nx no => (entry _ _ _ mk mj).mpr ⟨mx,nx,no⟩⟩
  · intro s ms ns
    obtain ⟨sub,sz⟩ := labels.2 _ ms ns
    refine ⟨_,sub,by simpa only [mul_one,one_mul,show (1:Iℕ V)+1 = 2 by ring,mul_comm] using sz,?_⟩
    intro j mj x _ sx m
    obtain ⟨_,nx,fail⟩ := (entry _ _ _ h.num (sub _ mj)).mp m
    have xs := node_compare sc nx ns nx (fun _ t => t) sx (fun _ t => t)
    exact fail ((V.laws.ext _ _ fun _ => ⟨sx _,xs _⟩) ▸ mj)
  intro k lt s _ ns
  refine ⟨?_,.inl ?_⟩
  · intro j mj m
    have eq := node_level ns ((entry _ _ _ k.num mj).mp m).2.1
    exact lt.ne (ProductSpace.N.ext eq)
  intro j mj v _ x _ _ m
  exact (entry _ _ _ (k+1).num mj).mpr ((entry _ _ _ k.num mj).mp m)

theorem ordinary_positive (std : StandardApp V) (sc : Scale V.toSets Φ N)
    (tree : InternalTree.Tree V.toSets κ Φ N p T r) (nn : Norms V.toSets T p)
    {k h : Iℕ V} (nd : Node V.toSets κ N r k.val) (kh : k ≤ h)
    (large : 16 ≤ internalExp 2 k) (norm : MinNorm V p T (1:Iℕ V).val)
    (mass : Sustains V κ N p T r (1:Iℕ V).val (2:Iℕ V).val)
    (labels : HalfLabels V κ N T h.val J L) :
    ∃ G, V.sub G J ∧ number V J ≤ 8*number V G ∧
      ∀ j, V.mem j G → ∃ q U, InternalTree.Condition V.toSets κ Φ N q ∧
        InternalTree.Refines V.toSets q p ∧ InternalTree.Tree V.toSets κ Φ N q U r ∧
        ∀ x, V.mem x U → Node V.toSets κ N x h.val → V.mem j (V.app L x) := by
  obtain ⟨B,sys,fail⟩ := plain_labels std sc labels
  obtain ⟨G,sub,ge,good⟩ := many_refinements std sc tree nn nd kh large norm mass sys
  refine ⟨G,sub,ge,?_⟩
  intro j mj
  obtain ⟨q,U,cq,qp,tq,dis⟩ := good _ mj
  exact ⟨q,U,cq,qp,tq,fun x mx nx => Classical.byContradiction fun no => dis _ mx
    (fail _ _ _ k.num (sub _ mj) (refined_domain tree tq qp _ mx) nx no)⟩

end
end IU11121.Spectra.FreshRows
