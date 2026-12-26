import IU841Ordinal

/-! Translate the alternating turn set into the actual even/odd indexed
game convention. The induction below runs on the model's omega. -/
open FirstOrder FirstOrder.Language
namespace IU841.Link
universe u
variable {M : Type u} [Language.graph.Structure M] {d : Data M} {K : M}

theorem succAdd (h : d.ZF) {x y z i j : M} (ha : d.na x y z)
    (si : sc x i) (sj : sc z j) : d.na i y j := by
  have t : ∀ n, d.N n → ∃ r s, d.na x n r ∧ sc r s ∧ d.na i n s := by
    apply h.natInd (fun n => ∃ r s, d.na x n r ∧ sc r s ∧ d.na i n s)
    · change Form.P (fun v : Fin 1 → M => ∃ r s, d.na x (v 0) r ∧ sc r s ∧ d.na i (v 0) s)
      apply Form.ex
      apply Form.ex
      exact Form.both (Form.naDef d (Form.param _) (Form.varAt _) (Form.varAt _))
        (Form.both (Form.scDef (Form.varAt _) (Form.varAt _))
          (Form.naDef d (Form.param _) (Form.varAt _) (Form.varAt _)))
    · exact ⟨_,_,addZero h ha.1,si,addZero h (nextN h ha.1 si)⟩
    · rintro n k _ sk ⟨r,s,hr,ss,hs⟩
      obtain ⟨v,sv,_⟩ := h.inductiveNat.2 s hs.2.2.1
      exact ⟨_,_,addSucc h hr sk ss,sv,addSucc h hs sk sv⟩
  obtain ⟨r,s,hr,ss,hs⟩ := t y ha.2.1
  obtain rfl := addUnique h hr ha
  obtain rfl := h.unique ss sj
  exact hs

theorem parity (h : d.ZF) {t : M}
    (turn : ∀ i j, d.N i → sc i j → (E j t ↔ ¬ E i t)) :
    ∀ n, d.N n → ∃ k l, d.na k k l ∧ (E l t ↔ E d.z t) ∧ (n = l ∨ sc l n) := by
  apply h.natInd (fun n => ∃ k l, d.na k k l ∧ (E l t ↔ E d.z t) ∧ (n = l ∨ sc l n))
  · change Form.P (fun v : Fin 1 → M =>
      ∃ k l, d.na k k l ∧ (E l t ↔ E d.z t) ∧ (v 0 = l ∨ sc l (v 0)))
    apply Form.ex
    apply Form.ex
    exact Form.both (Form.naDef d (Form.varAt _) (Form.varAt _) (Form.varAt _))
      (Form.both (Form.equiv (Form.mem (Form.varAt _) (Form.param _))
        (Form.mem (Form.param _) (Form.param _)))
        (Form.either (Form.equal (Form.varAt _) (Form.varAt _))
          (Form.scDef (Form.varAt _) (Form.varAt _))))
  · exact ⟨_,_,addZero h h.inductiveNat.1,Iff.rfl,.inl rfl⟩
  · rintro i j hi sj ⟨k,l,hl,et,rfl|si⟩
    · exact ⟨_,_,hl,et,.inr sj⟩
    · obtain ⟨u,su,_⟩ := h.inductiveNat.2 k hl.1
      refine ⟨u,j,addSucc h (succAdd h hl su si) su sj,?_,.inl rfl⟩
      rw [turn i j hi sj, turn l i hl.2.2.1 si, not_not, et]

theorem histSpace (h : d.ZF) {s : M} (hs : fn d.hist d.N s) : ∃ b, spec b d.hist := by
  obtain ⟨u,hu⟩ := h.union s
  obtain ⟨v,hv⟩ := h.union u
  have hd : (Set.univ : Set M).Definable₁ Language.graph {x | d.hist x} := by
    change Form.P (fun v : Fin 1 → M => ∃ n, d.N n ∧ fn (el n) d.N (v 0))
    apply Form.ex
    exact Form.both (Form.mem (Form.varAt _) (Form.param _))
      (Form.fnDef (Form.elDef d.w) (Form.varAt _) (Form.varAt _))
  obtain ⟨b,hb⟩ := h.separation _ hd v
  refine ⟨b,fun x => (hb x).trans ⟨And.right,fun hx => ⟨?_,hx⟩⟩⟩
  obtain ⟨y,⟨_,p,hp,a,c,ha,_,hac⟩,_⟩ := hs.2 x hx
  exact (hv _).mpr ⟨a,(hu _).mpr ⟨p,hp,(hac _).mpr (.inl rfl)⟩,(ha _).mpr (.inl rfl)⟩

theorem strategy822 (h : d.ZF) {s : M} (hs : fn d.hist d.N s) :
    IU822Internal.strategy s := by
  obtain ⟨b,hb⟩ := histSpace h hs
  refine ⟨_,b,omega822 h,?_,(graph822 _ _ _).mpr ?_⟩
  · intro x
    simp only [memDef,hist822 h]
    exact hb x
  · have eq : el b = d.hist := funext fun x => propext (hb x)
    rw [eq]
    exact hs

theorem apSub {a b i x : M} (u : sub a b) (ha : ap a i x) : ap b i x := by
  obtain ⟨p,hp,op⟩ := ha
  exact ⟨p,u _ hp,op⟩

theorem prefUnique (h : d.ZF) {f g x n : M} (hx : fn d.N d.N x)
    (hf : fn (el n) d.N f) (hs : sub f x) (hg : IU822Internal.prefixOf x g n) : f = g := by
  have hh := ((hist822 h _ _).mp hg.1).2
  have eq : ∀ i, E i n → ∀ y, ap g i y ↔ ap x i y := by
    simpa only [memDef,app822] using hg.2
  apply graphExt h hf.1 hh.1
  intro i a
  constructor
  · exact fun e => (eq i (apTyped hf.1 e).1 a).mpr (apSub hs e)
  · intro e
    have hi := (apTyped hh.1 e).1
    obtain ⟨y,⟨_,hy⟩,_⟩ := hf.2 i hi
    exact apUnique hx (apSub hs hy) ((eq i hi a).mp e) ▸ hy

theorem ad822 (h : d.ZF) (ad : d.AD) : IU822Internal.internalAD M := by
  intro P hp
  obtain ⟨t,s,st,turn,hs,win⟩ := ad P fun x hx =>
    (baire822 h _).mp (hp x ((memDef _ _).mpr hx))
  refine ⟨s,strategy822 h hs,?_⟩
  by_cases e : E d.z t
  · left
    intro x hx plays
    have fx := (baire822 h _).mp hx
    refine (memDef _ _).mpr ((win x fx ?_).mpr e)
    intro n f a hn hf sf sa
    obtain ⟨k,l,hl,et,rfl|si⟩ := parity h turn n (st _ hn)
    · obtain ⟨m,g,b,hm,hg,gb,xb⟩ := plays k ((nat822 h k).mpr hl.1)
      obtain rfl := addUnique h ((add822 h _ _ _).mp hm) hl
      obtain rfl := prefUnique h fx hf sf hg
      obtain rfl := apUnique hs sa ((app822 _ _ _).mp gb)
      exact (app822 _ _ _).mp xb
    · exact ((turn l n hl.2.2.1 si).mp hn (et.mpr e)).elim
  · right
    intro x hx plays hh
    have fx := (baire822 h _).mp hx
    refine e ((win x fx ?_).mp ((memDef _ _).mp hh))
    intro n f a hn hf sf sa
    obtain ⟨k,l,hl,et,rfl|si⟩ := parity h turn n (st _ hn)
    · exact (e (et.mp hn)).elim
    · obtain ⟨m,j,g,b,hm,sj,hg,gb,xb⟩ := plays k ((nat822 h k).mpr hl.1)
      obtain rfl := addUnique h ((add822 h _ _ _).mp hm) hl
      obtain rfl := h.unique ((succ822 _ _).mp sj) si
      obtain rfl := prefUnique h fx hf sf hg
      obtain rfl := apUnique hs sa ((app822 _ _ _).mp gb)
      exact (app822 _ _ _).mp xb
end IU841.Link
