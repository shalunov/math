import LoomWide
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4500000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU16410.CohenRealization
namespace IU13B2.Dyadic.InternalTree.Loom
open IU11121.Forcing IU11121.Extension FirstTrace StemCode Cross Construction Reading Rise
variable {V E : ZFCModel.{0}} {X Y U A B H K T S a b c f g i j k x y z : V.obj}
variable {F R L P N D Q p q r d s t u v w n m l π τ : V.obj}
variable {W : Stock V} {e : Inclusion V E} {G : Set V.obj}

open Fragment
variable {J : V.obj}

/-- For a dense set we need only one witness per possible stem. It need
not contain the weaker hand, because that hand can be adjoined afterwards. -/
def Across (V : ZFCModel.{0}) (Q a B : V.obj) :=
  ∀ s J, V.mem (V.ordered s J) Q → ∃ t K, V.mem (V.ordered t K) B ∧
    Compare V V.omega (C V) a t J s J

def Covered (V : ZFCModel.{0}) (a q : V.obj) :=
  ∀ s J, q = V.ordered s J → ∀ x, V.mem x J → Has V a x

def CoveredCut (V : ZFCModel.{0}) (U : V.obj) :=
  ∀ D a, V.mem D U → V.mem a U →
    ∃ B, V.mem B U ∧ ∀ q, V.mem q B ↔ V.mem q D ∧ Covered V a q

theorem regular_covered (h : Universe V k d H) : CoveredCut V H := by
  intro D a m _
  obtain ⟨_,b⟩ := V.cut D (V.env a) (fun e => Covered V (e 1) (e 0))
    (by unfold Covered Has; int16410)
  exact ⟨_,h.subset m (fun _ i => ((b _).mp i).1),b⟩

theorem across (o : LocalOps V U) (c : CoveredCut V U)
    (r : FirstTrace.Roster V U X P) (w : Portion V U W.Q Q)
    (q : V.mem Q U) (v : ValidStems W S) (s : V.mem S U)
    (g : FilterOver V U P F) (e : Edges V X Q (V.sUnion F) L)
    (n : V.mem N U) (t : ReadsTable V Q N F D) (m : DenseOn V Q L D) :
    ∃ a B, V.mem a F ∧ V.mem B U ∧ V.sub B D ∧ Fixed V a B ∧ Across V Q (V.sUnion F) B := by
  obtain ⟨b,k,y,u,z⟩ := o
  have l := local_stems b.1.toOperations k v s
  obtain ⟨a,i,p⟩ := meet_question g (z.1 _ _ _ _ r.order q n s) (by
    intro x h
    obtain ⟨_,d,l₀,f⟩ := pin_all b.1.toBasis y u k r w q n l h
    exact ⟨_,⟨d,h,l₀⟩,f⟩)
  have h := ((r.entries _).mp (g.sub _ i)).1
  obtain ⟨Y,j,d⟩ := z.2.1 _ _ _ _ r.order q n h
  obtain ⟨B,f,o⟩ := c _ _ j h
  refine ⟨a,B,i,f,?_,fun _ _ _ h eq => ((o _).mp h).2 _ _ eq,?_⟩
  · intro x a
    obtain ⟨a,t₀,p₀,n₀,r₀⟩ := (d _).mp ((o _).mp a).1
    exact (t _).mpr ⟨a,t₀,g.weaker _ _ i p₀ r₀,n₀⟩
  intro s₀ J x
  obtain ⟨u,h₀,k₀⟩ := m.2 _ x
  obtain ⟨s',K,y₀,rfl⟩ := split_stock W ((w _).mp (m.1 _ h₀)).2
  have cmp := broaden b.1.toBasis r w e (m.1 _ h₀) x k₀
  obtain ⟨q',t',l',e'⟩ := (t _).mp h₀
  obtain ⟨_,r₀,i₀,h₁⟩ := g.directed _ _ i l'
  obtain ⟨K',_,u₁,rfl,d₁,c₁⟩ := (p _ ((v _).mpr ⟨y₀.1,y₀.2.2⟩)).resolve_right
    (fun no => (no _ q' ⟨_,rfl⟩ _ (g.sub _ l') e').blocks (r.ok (g.sub _ r₀)) i₀ h₁)
  refine ⟨s',K',(o _).mpr ⟨(d _).mpr ⟨u₁,d₁⟩,?_⟩,cmp.1,refl _,cmp.2.2⟩
  intro _ _ eq
  exact (ordered_inj (M := V) eq).2 ▸ c₁

end IU13B2.Dyadic.InternalTree.Loom
