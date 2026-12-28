import TreeFusion
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU16410.CohenRealization
namespace IU13B2.Dyadic.InternalTree
variable {V : ZFCModel.{0}} {X Y U A B C₀ H K T S a b c f g i j k χ x y z : V.obj}
variable {E F R L P N D₀ Q p q r d s t u v w n m l : V.obj}

variable {W : Stock V} {J B₀ : V.obj}
variable {α β γ δ ε ζ η θ ι κ μ ν ξ ο ρ σ τ φ ψ : V.obj}

open FirstTrace

def Single (V : ZFCModel.{0}) (B : V.obj) :=
  ∀ s q r, V.mem q B → V.mem r B → StemAt V s q → StemAt V s r → q = r

def Sample (V : ZFCModel.{0}) (P Q N a B : V.obj) :=
  V.sub B Q ∧ Single V B ∧ (∀ q, V.mem q B → Support V P N a q) ∧
  ∀ s q t, V.mem q Q → StemAt V s q → V.mem t P → V.atPair N q t →
    ¬ Clash V a t → ∃ r, V.mem r B ∧ StemAt V s r

theorem count_single (k : StemCode.ValidStems W S) (b : V.sub B W.Q)
    (j : Single V B) : Count V B := by
  obtain ⟨_,r⟩ := V.relate B S (V.env B)
    (fun e => StemAt V (e 1) (e 0)) (by unfold StemAt; int16410)
  change V.Rel B S _ (fun x y => StemAt V y x) at r
  refine ZFCModel.trans (disjoint_codes r ?_ ?_) (stems_count k)
  · intro q h
    obtain ⟨s,K,p,rfl⟩ := split_stock W (b _ h)
    exact ⟨_,(k _).mpr ⟨p.1,p.2.2⟩,K,rfl⟩
  exact fun _ _ _ x y _ => j _ _ _ x y

theorem sample (k : StemCode.ValidStems W S)
    (e : ∀ s, V.mem s S → Resolved V P W.Q N s a) : ∃ B, Sample V P W.Q N a B := by
  let L := fun s q => StemAt V s q ∧ Support V P N a q
  obtain ⟨X,x⟩ := V.cut S (push W.Q (push P (push N (V.env a))))
    (fun t => ∃ q, V.mem q (t 1) ∧ StemAt V (t 0) q ∧ Support V (t 2) (t 3) (t 4) q)
    (by unfold StemAt Support; int16410)
  change ∀ s, V.mem s X ↔ V.mem s S ∧ ∃ q, V.mem q W.Q ∧ L s q at x
  obtain ⟨_,r⟩ := V.relate X W.Q (push P (push N (V.env a)))
    (fun t => StemAt V (t 0) (t 1) ∧ Support V (t 2) (t 3) (t 4) (t 1))
    (by unfold StemAt Support; int16410)
  change V.Rel X W.Q _ L at r
  obtain ⟨g,m,d⟩ := select r (fun _ h => ((x _).mp h).2)
  obtain ⟨B,w⟩ := image_graph m
  obtain ⟨b,_,z⟩ := w (ZFCModel.trans (sub_bound fun _ h => ((x _).mp h).1) (stems_count k))
  refine ⟨B,b,?_,?_,?_⟩
  · intro s q u h l y v
    obtain ⟨i,p,rfl⟩ := (z _).mp h
    obtain ⟨j,t,rfl⟩ := (z _).mp l
    obtain ⟨_,r₁⟩ := y
    obtain ⟨_,r₂⟩ := v
    obtain ⟨_,h₁⟩ := (d _ p).1
    obtain ⟨_,h₂⟩ := (d _ t).1
    rw [(ordered_inj (M := V) (h₁.symm.trans r₁)).1,(ordered_inj (M := V) (h₂.symm.trans r₂)).1]
  · intro q h
    obtain ⟨_,p,rfl⟩ := (z _).mp h
    exact (d _ p).2
  intro s q t h l m u c
  obtain ⟨K,rfl⟩ := l
  have y := (stock_pair W _ _).mp h
  have j := (k _).mpr ⟨y.1,y.2.2⟩
  have i := (x s).mpr ⟨j,(e _ j).resolve_right (fun b => c (b _ h ⟨K,rfl⟩ _ m u))⟩
  exact ⟨_,(z _).mpr ⟨s,i,rfl⟩,(d _ i).1⟩

theorem Sample.larger (l : Sample V P Q N a B) (m : V.sub a b) : Sample V P Q N b B := by
  refine ⟨l.1,l.2.1,?_,?_⟩
  · intro q e
    obtain ⟨_,r,n,k⟩ := l.2.2.1 _ e
    exact ⟨_,r,n,down k m⟩
  intro s q t h y j n c
  apply l.2.2.2 _ _ _ h y j n
  rintro ⟨x,y,z,u,v,d⟩
  exact c ⟨x,y,z,m _ u,v,d⟩

end IU13B2.Dyadic.InternalTree
