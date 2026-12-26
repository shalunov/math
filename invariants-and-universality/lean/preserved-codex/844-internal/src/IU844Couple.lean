import IU844SparseGame
namespace IU844
universe u
variable {M : Type u} [L.Structure M]
variable {w c b D F G r t p q i j n k x d m H S Z f g : M} {first : Prop}
set_option maxHeartbeats 23000000
set_option maxRecDepth 7000

theorem Follows.move (h : Follows w S p first) (l : Follows w S q first)
    (zf : ZF M) (hw : Omega w) (win : Wins w Z S first) (mp : Maps p w w)
    (mq : Maps q w w) (hi : i ∈ᵐ w) (turn : Even w i ↔ first)
    (eq : PrefixEq p q i) : ∀ x, App p i x ↔ App q i x := by
  obtain ⟨s,ms,sp⟩ := zf.initial mp (zf.natSub hw hi)
  obtain ⟨H,hh,ss⟩ := win.1
  obtain ⟨a,sa⟩ := ss.1.total ((hh s).2 ⟨i,hi,ms⟩)
  have pa := h i hi turn s ms sp a sa
  have qa := l i hi turn s ms (sp.trans eq) a sa
  exact fun _ => ⟨fun b => mp.1.unique pa b ▸ qa,fun b => mq.1.unique qa b ▸ pa⟩

theorem Follows.before (h : Follows w S p first) (l : Follows w S q first)
    (zf : ZF M) (hw : Omega w) (win : Wins w Z S first) (mp : Maps p w w)
    (mq : Maps q w w) (hi : i ∈ᵐ w)
    (other : ∀ j, j ∈ᵐ i → ¬ (Even w j ↔ first) → ∀ x, App p j x ↔ App q j x) :
    PrefixEq p q i := by
  let good := fun j => Sub j i → PrefixEq p q j
  have d : PredD (fun v : Fin 1 → M => good (v 0)) := by
    unfold good Sub PrefixEq
    inside
  refine zf.inductionOn hw good d (fun a e _ x hx => absurd hx (e x)) ?_ i hi (.refl _)
  intro a u aw su prev le j ju
  have pr := prev (su.sub.trans le)
  rcases (su j).1 ju with ja|rfl
  · exact pr j ja
  · by_cases turn : Even w j ↔ first
    · exact h.move l zf hw win mp mq aw turn pr
    · exact other j (le j ju) turn

theorem DoubleRun.reflect (hd : DoubleRun w D) (zf : ZF M) (hw : Omega w)
    (di : App D n i) (dj : App D m j) (ij : i ∈ᵐ j) : n ∈ᵐ m := by
  rcases zf.trichotomy hw (hd.1.1.domain di) (hd.1.1.domain dj) with a|a|a
  · exact a
  · subst m
    exact absurd (hd.1.1.unique di dj ▸ ij : j ∈ᵐ j) (zf.not_mem_self _)
  · exact absurd (hd.strict zf hw dj di a) (zf.asymm ij)

theorem Answers.before (a : Answers w D p F r) (a' : Answers w D q G t)
    (zf : ZF M) (hw : Omega w) (hd : DoubleRun w D)
    (win : Wins w Z S True) (mp : Maps p w w) (mq : Maps q w w)
    (fp : Follows w S p True) (fq : Follows w S q True)
    (mf : Maps F w w) (mg : Maps G w w) (mr : Maps r w w) (mt : Maps t w w)
    (di : App D n i) (ef : PrefixEq F G n) (er : PrefixEq r t n) :
    ∀ x, App p i x ↔ App q i x := by
  have hi := hd.1.2 n i (hd.1.1.domain di) di
  refine fp.move fq zf hw win mp mq hi (iff_true_intro (hd.even zf hw di))
    (fp.before fq zf hw win mp mq hi ?_)
  intro j ji skip
  rcases hd.parity zf hw (zf.natSub hw hi j ji) with ⟨m,dj⟩|⟨m,k,dk,sj⟩
  · exact absurd (iff_true_intro (hd.even zf hw dj)) skip
  have mn := hd.reflect zf hw dk di (zf.transitiveNat hw hi j ji k sj.mem)
  have mw := hd.1.1.domain dk
  obtain ⟨d,l,e,b,u,dd,sl,fe,rb,pu,ju⟩ := a m mw
  obtain ⟨d',l',e',b',u',dd',sl',ge,tb,pu',ju'⟩ := a' m mw
  obtain rfl := hd.1.1.unique dk dd
  obtain rfl := hd.1.1.unique dk dd'
  obtain rfl := zf.succUnique sj sl
  obtain rfl := zf.succUnique sj sl'
  obtain rfl := mg.1.unique ((ef m mn e).1 fe) ge
  obtain rfl := mt.1.unique ((er m mn b).1 rb) tb
  obtain rfl := (hd.pairTotal zf hw (mf.2 m e mw fe) (mr.2 m b mw rb)).unique pu pu'
  exact fun _ => ⟨fun h => mp.1.unique ju h ▸ ju',fun h => mq.1.unique ju' h ▸ ju⟩

theorem Demands.before (a : Demands D f p) (a' : Demands D g q)
    (zf : ZF M) (hw : Omega w) (hd : DoubleRun w D)
    (win : Wins w Z S False) (mp : Maps p w w) (mq : Maps q w w)
    (fp : Follows w S p False) (fq : Follows w S q False)
    (mf : Maps f w w) (di : App D n i) (ef : PrefixEq f g n) : PrefixEq p q i := by
  have hi := hd.1.2 n i (hd.1.1.domain di) di
  refine fp.before fq zf hw win mp mq hi ?_
  intro j ji skip
  rcases hd.parity zf hw (zf.natSub hw hi j ji) with ⟨m,dj⟩|⟨m,k,dk,sj⟩
  · have mn := hd.reflect zf hw dj di ji
    obtain ⟨x,fx⟩ := mf.1.total (hd.1.1.domain dj)
    have px := a m j x dj fx
    have qx := a' m j x dj ((ef m mn x).1 fx)
    exact fun _ => ⟨fun h => mp.1.unique px h ▸ qx,fun h => mq.1.unique qx h ▸ px⟩
  · exact absurd (iff_false_intro (hd.odd zf hw dk sj)) skip

theorem Answers.read (a : Answers w D p F r) (a' : Answers w D q G t)
    (zf : ZF M) (hw : Omega w) (hd : DoubleRun w D) (mq : Maps q w w)
    (mf : Maps F w w) (mg : Maps G w w) (mr : Maps r w w) (mt : Maps t w w)
    (di : App D n i) (eq : PrefixEq p q i) : PrefixEq F G n ∧ PrefixEq r t n := by
  have hi := hd.1.2 n i (hd.1.1.domain di) di
  have both : ∀ j, j ∈ᵐ n → (∀ x, App F j x ↔ App G j x) ∧ (∀ x, App r j x ↔ App t j x) := by
    intro j jn
    have jw := zf.natSub hw (hd.1.1.domain di) j jn
    obtain ⟨d,l,e,b,u,dd,sl,fe,rb,pu,ju⟩ := a j jw
    obtain ⟨d',l',e',b',u',dd',sl',ge,tb,pu',ju'⟩ := a' j jw
    obtain rfl := hd.1.1.unique dd dd'
    obtain rfl := zf.succUnique sl sl'
    have li : l ∈ᵐ i := (zf.succBelow hw hi sl (hd.strict zf hw dd di jn)).resolve_right (by
      intro h
      subst l
      exact hd.odd zf hw dd sl (hd.even zf hw di))
    obtain rfl := mq.1.unique ((eq l li u).1 ju) ju'
    obtain ⟨rfl,rfl⟩ := pu.injective pu' zf hw hd (mr.2 j b jw rb) (mt.2 j b' jw tb)
    exact ⟨fun _ => ⟨fun h => mf.1.unique fe h ▸ ge,fun h => mg.1.unique ge h ▸ fe⟩,
      fun _ => ⟨fun h => mr.1.unique rb h ▸ tb,fun h => mt.1.unique tb h ▸ rb⟩⟩
  exact ⟨fun j h => (both j h).1,fun j h => (both j h).2⟩
end IU844
