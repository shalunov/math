import RiseTarget
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3500000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU16410.CohenRealization
namespace IU13B2.Dyadic.InternalTree.Rise
variable {V : ZFCModel.{0}} {X Y U A B C₀ H K T S a b c f g i j k χ x y z : V.obj}
variable {E F R L P N D₀ Q p q r d s t u v w n m l : V.obj}
variable {W : Stock V} {J B₀ Z : V.obj}
variable {α β γ δ ε ζ η θ ι κ μ ν ξ ο ρ σ τ φ ψ : V.obj}
open IU11121.Forcing IU11121.Extension FirstTrace StemCode
variable {O : IU11121.Forcing.Order V.toSets} {G : Set V.obj}

/-- The walk stays in the exact set S of eligible first coordinates. -/
theorem settle (h : V.sub S (pres V).carrier) (e : V.mem p S)
    (j : Count V B) (k : Count V T) :
    ∃ a, Refines (first V) a p ∧ ∀ Z s, V.mem Z B → V.mem s T →
      ∃ b, V.mem b S ∧ V.sub b a ∧ Settles V S Z s b := by
  obtain ⟨H,l,t⟩ := tasks S j k
  obtain ⟨D,m,u⟩ := count_union l (Cross.single_count V S)
  obtain ⟨f,w⟩ := walk_small h e m ⟨S,(u _).mpr (.inr ((V.laws.pair_spec _ _ _).mpr (.inl rfl)))⟩
  obtain ⟨a,c⟩ := master_exists w.desc
  refine ⟨a,w.start ▸ c.lower _ V.laws.infinity.1.1,?_⟩
  intro Z s y z
  obtain ⟨_,b,d⟩ := t _ _ y z
  obtain ⟨n,i,q⟩ := w.meets _ ((u _).mpr (.inl b)) (task_dense d)
  exact ⟨_,(w.rows.2 _ i).1,(c.lower _ i).2.2,((d _).mp q).2⟩

def Part (V : ZFCModel.{0}) (M b : V.obj) := ∃ y, V.atPair M b y

theorem parts (W : Stock V) (h : ∀ x, V.mem x U → Triple W x) :
    ∃ S, V.sub S (pres V).carrier ∧ ∀ b, V.mem b S ↔ Part V U b := by
  obtain ⟨S,c⟩ := V.cut (pres V).carrier (V.env U) (fun e => Part V (e 1) (e 0))
    (by unfold Part; int16410)
  refine ⟨_,fun _ i => ((c _).mp i).1,?_⟩
  intro b
  refine (c _).trans ⟨And.right,fun e => ⟨?_,e⟩⟩
  obtain ⟨y,m⟩ := e
  obtain ⟨_,_,w,_,_,r⟩ := h _ m
  obtain ⟨rfl,_⟩ := ordered_inj (M := V) r
  exact ((pres V).valid _).mpr w

def Echo (V : ZFCModel.{0}) (U Z Y : V.obj) :=
  ∀ s b t, Part V U b → V.sub b t → Mark V Y s t →
    ∃ r, Part V U r ∧ V.sub b r ∧ Mark V Z s r

def Linked (W : Stock V) (x y : V.obj) :=
  ∃ z, Refines (tripleOrder W) z x ∧ Refines (tripleOrder W) z y

def CoversSet (W : Stock V) (Z y : V.obj) :=
  ∀ x, Refines (tripleOrder W) x y → ∃ u, V.mem u Z ∧ Linked W x u

end IU13B2.Dyadic.InternalTree.Rise
