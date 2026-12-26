import IU841Numeric
open FirstOrder FirstOrder.Language
namespace IU841.Link
universe u
variable {M : Type u} [Language.graph.Structure M] {d : Data M} {K : M}

variable {L : M}
theorem zeroLower (h : d.Inputs K) {v : M} (nv : d.num v) : le d.O v := by
  obtain ⟨a,t,_⟩ := matchExists h nv
  exact (matchOrder h (matchZero h) t).mpr (fun _ hz => ((h.zf.empty _).mp hz).elim)

theorem addition (h : d.Inputs K) : d.Addition := by
  refine ⟨fun _ _ _ _ => plusUnique h,fun _ _ _ _ => plusCancel h,?_⟩
  intro t tc v nv
  obtain ⟨B,eB⟩ := (nativeBor h).1
  let A (a u : M) := (E t a → u = v) ∧ (¬ E t a → u = d.O)
  have da : Binary A := by
    intro α x y hx hy
    exact Form.both (Form.imp (Form.mem (Form.param _) hx) (Form.equal hy (Form.param _)))
      (Form.imp (Form.neg (Form.mem (Form.param _) hx)) (Form.equal hy (Form.param _)))
  obtain ⟨r,fr,er⟩ := collect h.zf B d.num A da (by
    intro a _
    by_cases e : E t a
    · exact ⟨v,⟨fun _ => rfl,fun u => (u e).elim⟩,fun _ p => p.1 e⟩
    · exact ⟨d.O,⟨fun u => (e u).elim,fun _ => rfl⟩,fun _ p => p.2 e⟩) (by
    intro a u _ p
    by_cases e : E t a
    · exact (p.1 e).symm ▸ nv
    · exact (p.2 e).symm ▸ h.zero)
  have F := (nativeBor h).2
  have gr : fn d.bor d.num r := fn842.mp ((fn842.mpr fr).dom fun a => (eB a).symm)
  have zero : ∀ a, d.bor a → ¬ E t a → ap r a d.O :=
    fun _ ba e => (er _ _).mpr ⟨(eB _).mpr ba,fun u => (e u).elim,fun _ => rfl⟩
  have pos : ∀ a, d.bor a → E t a → ap r a v :=
    fun _ ba e => (er _ _).mpr ⟨(eB _).mpr ba,fun _ => rfl,fun u => (u e).elim⟩
  refine ⟨r,⟨gr,zero d.z ((bor822 h _).mp (IU822Internal.zf_borel_empty (zf822 h.zf) (zero822 h.zf))) (fun ez => (h.zf.empty t).mp ez),?_,?_⟩,
    pos _ F.full tc,fun _ _ au => ((er _ _).mp au).2⟩
  · intro a b x y ax by' dis
    obtain ⟨u,bu,su⟩ := (zf842 h.zf).fieldUnion F (apTyped gr.1 ax).1 (apTyped gr.1 by').1
    by_cases ta : E t a
    · rw [((er _ _).mp ax).2.1 ta,((er _ _).mp by').2.2 (fun tb => dis ⟨_,ta,tb⟩)]
      exact ⟨u,v,su,pos _ bu ((su _).mpr (.inl ta)),swapAdd h (plusZero h nv)⟩
    · rw [((er _ _).mp ax).2.2 ta]
      by_cases tb : E t b
      · rw [((er _ _).mp by').2.1 tb]
        exact ⟨u,v,su,pos _ bu ((su _).mpr (.inr tb)),plusZero h nv⟩
      · rw [((er _ _).mp by').2.2 tb]
        exact ⟨u,d.O,su,zero _ bu (fun tu => ((su _).mp tu).elim ta tb),plusZero h h.zero⟩
  · intro f hf _
    obtain ⟨a,ba,ua⟩ := F.unions f (fn842.mpr hf)
    by_cases ta : E t a
    · obtain ⟨i,b,_,ib,tb⟩ := (ua t).mp ta
      refine ⟨a,v,(toUn hf).mp ua,pos _ ba ta,nv,?_,fun _ _ ub =>
        ub v ⟨i,b,ib,pos b (apTyped hf.1 ib).2 tb⟩⟩
      rintro x ⟨j,c,_,cx⟩
      by_cases e : E t c
      · rw [((er _ _).mp cx).2.1 e]
        exact leRefl h nv
      · rw [((er _ _).mp cx).2.2 e]
        exact zeroLower h nv
    · refine ⟨a,d.O,(toUn hf).mp ua,zero _ ba ta,h.zero,?_,fun _ nr _ => zeroLower h nr⟩
      rintro x ⟨j,c,jc,cx⟩
      have e : ¬ E t c := fun tc => ta ((ua t).mpr ⟨j,c,(apTyped hf.1 jc).1,jc,tc⟩)
      rw [((er _ _).mp cx).2.2 e]
      exact leRefl h h.zero

theorem shift (h : d.ZF) : ∃ J, d.shift J := by
  obtain ⟨B,hB⟩ := (zf842 h).product d.w d.w
  let R (p t : M) := ∃ n i j, op n i p ∧ d.na n i j ∧ sc j t
  have dr : Binary R := by
    intro α x y hx hy
    apply Form.ex
    apply Form.ex
    apply Form.ex
    exact Form.both (Form.opDef (Form.varAt _) (Form.varAt _)
      (Form.liftV (Form.liftV (Form.liftV hx))))
      (Form.both (Form.naDef d (Form.varAt _) (Form.varAt _) (Form.varAt _))
      (Form.scDef (Form.varAt _) (Form.liftV (Form.liftV (Form.liftV hy)))))
  obtain ⟨J,_,e⟩ := h.graphSet (A := B) (B := d.w) R dr (by
    rintro p t ⟨n,i,j,op,a,s⟩
    exact ⟨(hB _).mpr ⟨n,i,a.1,a.2.1,op⟩,nextN h a.2.2.1 s⟩)
  refine ⟨J,?_⟩
  intro n hn i hi
  obtain ⟨j,a⟩ := addExists h hn hi
  obtain ⟨k,s,nk⟩ := h.inductiveNat.2 j a.2.2.1
  refine ⟨k,nk,(zf842 h).neZero ((s _).mpr (.inr rfl)),⟨j,a,s⟩,?_⟩
  intro p op t
  refine (e p t).trans ⟨?_,?_⟩
  · rintro ⟨u,v,w,op',a',s'⟩
    obtain ⟨rfl,rfl⟩ := opUnique op op'
    obtain rfl := addUnique h a a'
    exact h.unique s' s
  · rintro rfl
    exact ⟨n,i,j,op,a,s⟩
end IU841.Link
