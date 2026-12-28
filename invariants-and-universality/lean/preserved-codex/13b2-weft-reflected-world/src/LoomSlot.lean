import LoomTransition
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

variable {φ ψ : Formula} {D₀ : V.obj} {O : IU11121.Forcing.Order V.toSets}

def Slot (V : ZFCModel.{0}) (F N k t u : V.obj) :=
  V.mem (interpret V F u) (interpret V F N) ∧
    Lookup V V.omega (C V) k (interpret V F u) t

def Obtained (s : Cross.Stage V P L T D₀ Q R a)
    (M : Presentation (internalOrder s.it.orderOn)) (g : Generic (internalOrder s.it.orderOn) G)
    (k : V.obj) (F t : (extension M g).obj) :=
  let E := extension M g
  let e := checkInclusion M g
  ∃ (j : Inclusion (s.world g) E) (A : Stock (s.world g))
    (z : Generic (tripleOrder A) (s.active g A)) (i : Inclusion (Ext (factor_first z)) E) (r : E.obj),
    (∀ u, j.j ((checkInclusion s.site (s.before g)).j u) = e.j u) ∧
    F = j.j (filterObj s.site (s.before g)) ∧
    (∀ u, j.j ((s.before g).name u) = interpret E F (e.j u)) ∧
    (∀ u, i.j (ck (factor_first z) u) = j.j u) ∧
    FromStems i (secondFilter z) r ∧ E.mem t (C E) ∧ Captures E (e.j k) r t

theorem exact_slot (s : Cross.Stage V P L T D₀ Q R a) (m : Mounted s N Y U S)
    (M : Presentation (internalOrder s.it.orderOn)) (g : Generic (internalOrder s.it.orderOn) G)
    (b : Numbering V B k) :
    let E := extension M g
    let e := checkInclusion M g
    ∃ F t, Obtained s M g k F t ∧
      (∀ x, E.mem x F ↔ E.mem x (filterObj M g) ∧ E.mem x (e.j Q)) ∧
      Openings E (e.j k) (interpret E F (e.j N)) ∧
      ∀ p x y, V.mem p P → Bank13B2.Prefix V p a x → Bank13B2.Prefix V p (V.succ a) y →
        (y ∈ G ↔ x ∈ G ∧ ∀ u, V.atPair p a u → Slot E F (e.j N) (e.j k) t (e.j u)) := by
  intro E e
  obtain ⟨j,h,c,d⟩ := segment_inclusion M g s.site (s.before g)
  obtain ⟨A⟩ := stock_exists (s.world g)
  obtain ⟨K,l,_,_,test,_,_⟩ := m.evaluated g A
  obtain ⟨z,u⟩ := active_tower s m M g j d A
  obtain ⟨i,f,r,t,w,v,n,dec⟩ := factor_read K z u (b.up e)
  let H := j.j (filterObj s.site (s.before g))
  have n₀ : interpret E H (e.j N) = j.j K.carrier := (d N).symm.trans (congrArg j.j l)
  refine ⟨H,t,⟨j,A,z,i,r,h,rfl,d,f,w,v,n⟩,c,n₀.symm ▸ old_openings K j (e.j k),?_⟩
  intro p x y p₀ l₀ l₁
  have x₀ := (s.left _).mpr ⟨(s.it.projections.restrict _ s.here _ _ p₀ l₀).1,prefix_early l₀⟩
  have y₀ := (s.right _).mpr ⟨(s.it.projections.restrict _ s.next _ _ p₀ l₁).1,prefix_early l₁⟩
  have xy := (Bank13B2.shorten l₁ (fun _ q => (V.mem_succ _ _).mpr (.inl q))).mpr l₀
  have l₂ (v) : V.atPair y a v ↔ V.atPair p a v :=
    (restrict_pair l₁ _ _).trans (and_iff_left ((V.mem_succ _ _).mpr (.inr rfl)))
  have l₃ (v) : (s.before g).name v ∈ s.active g A ↔ Slot E H (e.j N) (e.j k) t (e.j v) := by
    unfold Slot
    refine (dec ((s.before g).name v)).trans ?_
    rw [n₀,← show j.j ((s.before g).name v) = interpret E H (e.j v) from d v]
    exact and_congr (j.mem _ _).symm Iff.rfl
  exact (and_iff_left y₀).symm.trans ((test _ _ y₀ xy).trans (and_congr (and_iff_left x₀)
    (forall_congr' fun v => imp_congr (l₂ v) (l₃ v))))

end IU13B2.Dyadic.InternalTree.Loom
