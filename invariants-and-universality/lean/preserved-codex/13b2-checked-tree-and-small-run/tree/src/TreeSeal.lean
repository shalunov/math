import TreeChosen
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

open Fragment FirstTrace IU11121.Forcing

def Fixed (V : ZFCModel.{0}) (a B : V.obj) :=
  ∀ s J q, V.mem q B → q = V.ordered s J → ∀ x, V.mem x J → Has V a x

theorem fix_all (u : V.sub B W.Q) (c : Count V B) (m : Valid V a) :
    ∃ b, Refines (first V) b a ∧ Fixed V b B := by
  obtain ⟨I,w⟩ := FixLabels.collect_hands u
  have i := FixLabels.image_hands u w
  have e := FixLabels.union_bound i (FixLabels.image_small w c)
  have s : V.sub (V.sUnion I) (C V) := by
    intro x r
    obtain ⟨_,p,q⟩ := (V.laws.union_spec _ _).mp r
    exact ((W.handsets _).mp (i _ p)).1 _ q
  obtain ⟨b,r,p,_⟩ := extend_many m s e (zero_real V)
  exact ⟨b,r,fun s J q n v x y => p _ ((V.laws.union_spec _ _).mpr
    ⟨J,(w _).mpr ⟨_,n,s,v⟩,y⟩)⟩

theorem revert_compare (v : Valid V b) (l : V.sub a b)
    (r : ∀ x, V.mem x K → Has V a x) (e : Compare V V.omega (C V) b s J t K) :
    Compare V V.omega (C V) a s J t K := by
  refine ⟨e.1,e.2.1,?_⟩
  intro x h
  obtain ⟨y,u,k,w⟩ := e.2.2 x h
  obtain ⟨z,f⟩ := r x h
  exact ⟨_,u,(v.2.1 x z y (l _ f) k) ▸ f,w⟩

theorem persisting (r : Defeat V V.omega (C V) W.Q a B s J L) (d : Fixed V a B)
    (l : V.sub a b) (k : V.sub L b) (v : Valid V b) :
    Defeat V V.omega (C V) W.Q b B s J L := by
  refine ⟨r.1,r.2.1,?_,?_⟩
  · intro x m y t
    have z := (r.2.1.2 _ m).2
    exact (v.2.1 _ _ _ (k _ z) t) ▸ z
  intro t K p m e g
  exact r.2.2.2 _ _ _ m e (g.imp (revert_compare v l (d _ _ _ m e)) id)

/-- The second output is either a dummy value or the condition whose
entire finite tape has been explicitly committed. -/
def Seal (V : ZFCModel.{0}) (o c P Q N a B u : V.obj) :=
  Sample V P Q N a B ∧ Fixed V a B ∧
  ((¬ ∃ s J L, Defeat V o c Q a B s J L) ∨
   ∃ s J L, u = V.ordered s J ∧ V.sub L a ∧ Defeat V o c Q a B s J L)

theorem sealing (W : Stock V) (N : V.obj) (v : Valid V p) :
    ∃ a B u, Refines (first V) a p ∧ V.mem u W.Q ∧
      Seal V V.omega (C V) (pres V).carrier W.Q N a B u := by
  obtain ⟨_,s⟩ := StemCode.valid_stems_exist W
  obtain ⟨x,l,e⟩ := fuse N W.Q (stems_count s) v
  obtain ⟨D,j⟩ := sample s e
  obtain ⟨y,h,m⟩ := fix_all j.1 (count_single s j.1 j.2.1) l.1
  have w := j.larger h.2.2
  by_cases k : ∃ s J L, Defeat V V.omega (C V) W.Q y D s J L
  · obtain ⟨s,J,L,r⟩ := k
    obtain ⟨_,t,rfl⟩ := r.1
    obtain ⟨a,g,b⟩ := Cross.add_packet h.1 ((defeat W).mp r).1
    refine ⟨_,_,_,g.trans (h.trans l),t,w.larger g.2.2,?_,.inr
      ⟨_,_,_,rfl,b,persisting (W := W) r m g.2.2 b g.1⟩⟩
    intro i K q z eq t u
    obtain ⟨_,n⟩ := m _ _ _ z eq _ u
    exact ⟨_,g.2.2 _ n⟩
  exact ⟨_,_,_,h.trans l,(stock_pair W _ _).mpr (empty_stock W),w,m,.inl k⟩

end IU13B2.Dyadic.InternalTree
