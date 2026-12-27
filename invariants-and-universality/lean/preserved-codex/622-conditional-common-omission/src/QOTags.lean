import QOMap
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2200000
set_option maxRecDepth 6500

open IU16410 IU621
namespace IU622Bind
universe u

variable {M : Sets.{u}} {A B U V k : M.obj}
namespace Iso
variable (e : Iso M A B)

/-- Lift the actual point or class map through the dependent sum. -/
theorem tagged (h : ZF M) (p : Paired M U) (q : Paired M V)
    (s : ∀ i x, M.atPair U i x → M.mem x A)
    (t : ∀ i y, M.atPair V i y → M.mem y B)
    (same : ∀ i x, M.mem x A → (M.atPair U i x ↔ M.atPair V i (M.app e.f x))) :
    ∃ d : Iso M U V, Preserves M U d.f ∧ Preserves M V d.g ∧
      (∀ i x, M.atPair U i x → M.app d.f (M.ordered i x) = M.ordered i (M.app e.f x)) ∧
      ∀ i y, M.atPair V i y → M.app d.g (M.ordered i y) = M.ordered i (M.app e.g y) := by
  let R := fun u v => ∃ i x y, u = M.ordered i x ∧ v = M.ordered i y ∧ M.atPair e.f x y
  have dr : D2 M R := by
    intro X _ _ u v
    unfold R
    apply Ctx.ex
    apply Ctx.ex
    apply Ctx.ex
    have i := Ctx.lift (Ctx.lift X.head)
    have x := Ctx.lift X.next.head
    have y := X.next.next.head
    exact Ctx.conj (Ctx.orderedEq h (Ctx.lift (Ctx.lift (Ctx.lift u))) i x)
      (Ctx.conj (Ctx.orderedEq h (Ctx.lift (Ctx.lift (Ctx.lift v))) i y)
        (Ctx.edge h (Ctx.const _ _) x y))
  have value {i x v} (r : R (M.ordered i x) v) : v = M.ordered i (M.app e.f x) := by
    obtain ⟨_,_,_,w,rfl,b⟩ := r
    obtain ⟨rfl,rfl⟩ := h.ordered_inj w
    rw [(h.map_eval e.map b).2]
  obtain ⟨f,mf,ev⟩ := h.graph U V dr (by
    intro u hu
    obtain ⟨i,x,rfl⟩ := p _ hu
    have hx := s i x hu
    exact ⟨_,(same i x hx).mp hu,⟨i,x,_,rfl,rfl,(e.map.2 _ hx).2⟩,fun _ _ r => value r⟩)
  have forward (i x) (r : M.atPair U i x) := value (ev _ r)
  have back (i y) (r : M.atPair V i y) : M.atPair U i (M.app e.g y) := by
    have m := t i y r
    exact (same _ _ (e.back.2 _ m).1).mpr (by rw [e.right _ m]; exact r)
  have fi : M.InjOn f U := by
    intro u v hu hv eq
    obtain ⟨i,x,rfl⟩ := p _ hu
    obtain ⟨j,y,rfl⟩ := p _ hv
    rw [forward i x hu,forward j y hv] at eq
    obtain ⟨rfl,b⟩ := h.ordered_inj eq
    exact congrArg (M.ordered i) (e.inj _ _ (s _ _ hu) (s _ _ hv) b)
  have fo : M.Onto f U V := by
    intro v hv
    obtain ⟨i,y,rfl⟩ := q _ hv
    exact ⟨_,back _ _ hv,by rw [forward _ _ (back _ _ hv),e.right _ (t _ _ hv)]⟩
  obtain ⟨d,rfl⟩ := of_bij h mf fi fo
  have inverse (i y) (r : M.atPair V i y) :
      M.app d.g (M.ordered i y) = M.ordered i (M.app e.g y) := by
    apply d.inj _ _ (d.back.2 _ r).1 (back _ _ r)
    rw [d.right _ r,forward _ _ (back _ _ r),e.right _ (t _ _ r)]
  exact ⟨d,fun i x r => ⟨_,forward i x r⟩,fun i y r => ⟨_,inverse i y r⟩,forward,inverse⟩

theorem product (h : ZF M) (p : Product M k A U) (q : Product M k B V) :
    ∃ d : Iso M U V, Preserves M U d.f ∧ Preserves M V d.g ∧
      ∀ i x, M.atPair U i x → M.app d.f (M.ordered i x) = M.ordered i (M.app e.f x) := by
  obtain ⟨d,df,dg,w,_⟩ := e.tagged h p.paired q.paired
    (fun _ _ r => ((p.pair h).mp r).2) (fun _ _ r => ((q.pair h).mp r).2)
    (fun i x hx => by rw [p.pair h,q.pair h,and_iff_left hx,and_iff_left (e.map.2 _ hx).1])
  exact ⟨d,df,dg,w⟩

theorem tags_iff (h : ZF M) (d : Iso M U V)
    (ef : Preserves M A e.f) (eg : Preserves M B e.g)
    (df : Preserves M U d.f) (dg : Preserves M V d.g) :
    TaggedBij M A U ↔ TaggedBij M B V := by
  have ab : TaggedBij M A B := ⟨e.f,e.map,e.inj,e.onto,ef⟩
  have ba : TaggedBij M B A := ⟨e.g,e.back,e.inv.inj,e.inv.onto,eg⟩
  have uv : TaggedBij M U V := ⟨d.f,d.map,d.inj,d.onto,df⟩
  have vu : TaggedBij M V U := ⟨d.g,d.back,d.inv.inj,d.inv.onto,dg⟩
  exact ⟨fun m => (ba.comp h m).comp h uv,fun m => (ab.comp h m).comp h vu⟩

end Iso
end IU622Bind
