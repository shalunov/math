import S4104Cuts
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 3000
namespace IU4104.Successive
open IU4102 IU4103 IU4103.Form IU4101 IU4102.Native
universe u
variable {V : Type u} [Membership V V]
variable {w a L C E Q θ K P j m z o : V}

variable {i u v J : V}

theorem cutSingle {T : V} (g : graph j (el θ) (fun k => le k a))
    (t : two T i i) (h : val j i v) : sup j T v := by
  intro x
  refine ⟨fun e => ⟨i,v,(t _).mpr (.inl rfl),h,e⟩,?_⟩
  rintro ⟨k,r,kt,kr,xr⟩
  have ki := ((t k).mp kt).elim id id
  subst k
  exact (unique g kr h) ▸ xr

/-- At a zero prefix the full rank-v lower interval is visible in one
specific successive quotient. The index i need not be countable. -/
theorem visibleInterval (H : ZF V) (ha : ord a) (ot : ord θ)
    (dom : internal (row Q a)) (G : PrefixGeometry Q a P) (lo : Attained Q P a)
    (r : Observations Q a θ K) (h : CutPullback Q a P θ K j m)
    (hi : i ∈ θ) (p : sup j i u) (zu : void u) (e : val j i v) (pos : ¬void v) :
    ∃ A, cls (row Q a) (meet K i) A ∧ emb (row Q v) (Restricted K i A) := by
  obtain ⟨T,t⟩ := H.2.2.2.1 i i
  have va := (typed h.1 e).2
  have ov := leOrd ha va
  obtain ⟨B,b,s⟩ := lo u v v (.inl (emptyBelow H zu ov pos)) va (baseTail H zu v ov)
  obtain ⟨A,c,l⟩ := classIntervalCarries H G ha (r.legalEmpty zu) h
    (ot.1 i hi) (singleSub t hi) p (cutSingle h.1 t e) dom b
  rw [singletonMeet t] at l
  exact ⟨A,c,compose H s l⟩

/-- The failure is witnessed by graphs *in the structure*, including
the entire restricted class map and an injection from its first row. -/
theorem firstPositiveObstruction (H : ZF V) (hw : omega w) (ha : ord a) (ot : ord θ)
    (lad : ladder w a L) (tw : tower w a L C E Q) (z0 : void z) (one : succ z o)
    (G : PrefixGeometry Q a P) (lo : Attained Q P a)
    (r : Observations Q a θ K) (h : CutPullback Q a P θ K j m)
    (hi : i ∈ θ) (p : sup j i u) (zu : void u) (e : val j i v) (pos : ¬void v) :
    ∃ A U q, cls (row Q a) (meet K i) A ∧ QuotientData K i A U q ∧
      emb (row Q v) (el U) ∧ emb (row Q o) (el U) := by
  have dom := rowSet tw.2.2.1 (show le a a from .inr rfl)
  obtain ⟨A,c,f⟩ := visibleInterval H ha ot dom G lo r h hi p zu e pos
  obtain ⟨U,q,d⟩ := restrictedExists H r hi c
  have va := (typed h.1 e).2
  have ov := leOrd ha va
  have ov' := upTo H ov (emptyBelow H z0 ov pos) one
  have t := IU4101.rowMono H tw lad ha hw (inhabitedCodes H hw tw ha G lo) ov' va
  have eq : Restricted K i A = el U := funext fun B => propext (d.1 B).symm
  rw [eq] at f
  exact ⟨A,U,q,c,d,f,compose H t f⟩

theorem vanishingCuts (H : ZF V) (hw : omega w) (ha : ord a) (ot : ord θ)
    (lad : ladder w a L) (tw : tower w a L C E Q) (z0 : void z) (one : succ z o)
    (G : PrefixGeometry Q a P) (lo : Attained Q P a)
    (r : Observations Q a θ K) (h : CutPullback Q a P θ K j m)
    (n : NoNext Q a θ K o) :
    ∃ J, PrefixCuts θ a j J ∧ (∀ i b, val J i b → void b) ∧
      ∀ i b, val j i b → void b := by
  obtain ⟨J,g⟩ := prefixCutsExist H ha h.1
  have step (i : V) (hi : i ∈ θ) (u v : V) (l : val J i u) (d : void u)
      (e : val j i v) : void v := by
    apply Classical.byContradiction
    intro pos
    obtain ⟨A,U,q,c,b,_,s⟩ := firstPositiveObstruction H hw ha ot lad tw z0 one G lo
      r h hi ((g.2 i u).mp l).2 d e pos
    apply n i hi A c
    have eq : el U = Restricted K i A := funext fun B => propext (b.1 B)
    exact eq ▸ s
  have vanish := allZero H ot g h.1 step
  refine ⟨J,g,vanish,fun i v e => ?_⟩
  have hi := (typed h.1 e).1
  obtain ⟨u,l⟩ := total g.1 (show le i θ from .inl hi)
  exact step i hi u v l (vanish i u l) e
end IU4104.Successive
