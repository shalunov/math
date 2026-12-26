import IU844Response

/-! Countable choice for sets of internal Baire reals, from internal AD alone. -/

namespace IU844
universe u
variable {M : Type u} [L.Structure M] {w D y p v z o A S : M} {R : M → M → Prop}
set_option maxHeartbeats 11200000

def Echo (w D p y : M) : Prop :=
  ∀ i j k, i ∈ᵐ w → Slot D i j → App y i k → App p j k

def Chooses (w D o : M) (R : M → M → Prop) (p : M) : Prop :=
  ∃ n y, App p o n ∧ Maps y w w ∧ R n y ∧ Echo w D p y

theorem FO.echo (w D : M) : Internal₂ (Echo w D) := by
  intro α x y hx hy
  unfold Echo Slot
  repeat' first | apply FO.succ | in_step

theorem Echo.unique (e : Echo w D p y) (f : Echo w D p v) (zf : ZF M) (hw : Omega w)
    (hd : DoubleRun w D) (mp : Maps p w w) (my : Maps y w w) (mv : Maps v w w) : y = v := by
  apply zf.graph_ext my.1 mv.1
  intro i hi a
  obtain ⟨j,hj⟩ := hd.slot hw hi
  obtain ⟨b,hb⟩ := my.1.total hi
  obtain ⟨c,hc⟩ := mv.1.total hi
  obtain rfl := mp.1.unique (e i j b hi hj hb) (f i j c hi hj hc)
  exact ⟨fun r => my.1.unique hb r ▸ hc,fun r => mv.1.unique hc r ▸ hb⟩

def Script (w D y z j k : M) : Prop :=
  (∃ i, i ∈ᵐ w ∧ Slot D i j ∧ App y i k) ∨
    ((¬ ∃ i, i ∈ᵐ w ∧ Slot D i j) ∧ k = z)

theorem scriptTotal (zf : ZF M) (hw : Omega w) (hd : DoubleRun w D)
    (my : Maps y w w) (hz : z ∈ᵐ w) (j : M) :
    ∃! k, k ∈ᵐ w ∧ Script w D y z j k := by
  by_cases h : ∃ i, i ∈ᵐ w ∧ Slot D i j
  · obtain ⟨i,hi,slot⟩ := h
    obtain ⟨k,hk⟩ := my.1.total hi
    refine ⟨k,⟨my.2 i k hi hk,.inl ⟨i,hi,slot,hk⟩⟩,?_⟩
    rintro a ⟨_,⟨l,_,e,ha⟩|⟨bad,_⟩⟩
    · obtain rfl := hd.slotInj zf hw slot e
      exact my.1.unique ha hk
    · exact absurd ⟨i,hi,slot⟩ bad
  · refine ⟨z,⟨hz,.inr ⟨h,rfl⟩⟩,?_⟩
    rintro a ⟨_,⟨i,hi,e,_⟩|⟨_,r⟩⟩
    · exact absurd ⟨i,hi,e⟩ h
    · exact r

theorem noChooserII (zf : ZF M) (hw : Omega w) (hd : DoubleRun w D)
    (ez : EmptySet z) (so : Succ z o)
    (nonempty : ∀ i, i ∈ᵐ w → ∃ y, Maps y w w ∧ R i y)
    (pay : ∀ p, p ∈ᵐ A ↔ Maps p w w ∧ Chooses w D o R p)
    (wins : Wins w A S False) : False := by
  have zw := zf.zmem hw ez
  have ow := zf.smem hw zw so
  have d : Internal₂ (fun _ k => k = z) := by
    intro α x y _ hy
    exact FO.eq hy (FO.const _)
  obtain ⟨s,hs,rs⟩ := zf.graphOf (fun _ k => k = z) o d
    fun _ _ => ⟨z,rfl,fun _ h => h⟩
  have ms : Maps s o w := ⟨hs,fun i k _ h => ((rs i k).1 h).2.symm ▸ zw⟩
  obtain ⟨H,hH,hS⟩ := wins.1
  have sh := (hH s).2 ⟨o,ow,ms⟩
  obtain ⟨n,hn⟩ := hS.1.total sh
  obtain ⟨y,my,ry⟩ := nonempty n (hS.2 s n sh hn)
  have dr : Internal₂ (Script w D y z) := by
    intro α x a hx ha
    unfold Script Slot
    repeat' first | apply FO.succ | in_step
  obtain ⟨p,hp,_⟩ := wins.respond zf hw dr (fun j _ => scriptTotal zf hw hd my zw j)
  have follows := hp.follows wins
  have pz : App p z z := by
    obtain ⟨k,hk⟩ := hp.1.1.total zw
    rcases hp.opponent zf hw zw (fun e => e.mp (firstEven zf hw ez)) hk with
      ⟨i,_,slot,_⟩|⟨_,e⟩
    · exact absurd (hd.later zf hw ez slot) (zf.not_mem_self _)
    · exact e ▸ hk
  have pre : PrefixEq s p o := by
    intro i hi k
    have iz := ((so i).1 hi).elim (fun h => absurd h (ez _)) id
    subst i
    rw [rs]
    exact ⟨fun h => h.2.symm ▸ pz,fun h => ⟨hi,hp.1.1.unique h pz⟩⟩
  have pn : App p o n := follows o ow (iff_false_intro (secondOdd ez so)) s ms pre n hn
  apply (wins.2 p hp.1 follows).1
  refine (pay p).2 ⟨hp.1,n,y,pn,my,ry,?_⟩
  intro i j k hi slot app
  obtain ⟨l,sl,hl⟩ := slot
  have jw := hd.1.2 l j (hd.1.1.domain hl) hl
  obtain ⟨v,hv⟩ := hp.1.1.total jw
  have hk := hp.opponent zf hw jw (fun e => e.mp (hd.even zf hw hl)) hv
  have slot' : Slot D i j := by
    exact ⟨l,sl,hl⟩
  have ev := (scriptTotal zf hw hd my zw j).unique (y₁ := v) (y₂ := k)
    ⟨hp.1.2 j v jw hv,hk⟩ ⟨my.2 i k hi app,.inl ⟨i,hi,slot',app⟩⟩
  exact ev ▸ hv

theorem AD.chooseReal (ad : AD w) (zf : ZF M) (hw : Omega w)
    (dR : Internal₂ R) (nonempty : ∀ n, n ∈ᵐ w → ∃ y, Maps y w w ∧ R n y) :
    ∃ f, Graph f w ∧ ∀ n y, App f n y → Maps y w w ∧ R n y := by
  obtain ⟨z,ez,hz⟩ := hw.1.1
  obtain ⟨o,so,ho⟩ := hw.1.2 z hz
  obtain ⟨D,hd⟩ := zf.doubleRun hw
  obtain ⟨W,hW⟩ := zf.mapsSpace w w
  obtain ⟨A,hA⟩ := zf.sep (Chooses w D o R) W (by
    unfold Chooses
    repeat' first | apply dR | apply FO.maps | apply FO.echo | in_step)
  have pay : ∀ p, p ∈ᵐ A ↔ Maps p w w ∧ Chooses w D o R p :=
    fun p => (hA p).trans (and_congr_left fun _ => hW p)
  rcases ad A (fun p hp => ((pay p).1 hp).1) with ⟨S,wins⟩|⟨S,wins⟩
  · obtain ⟨P,hP,rP⟩ := wins.constantBank zf hw
    let T := fun n y => Maps y w w ∧ R n y ∧ ∃ p, App P n p ∧ Echo w D p y
    have dt : Internal₂ T := by
      intro α x y hx hy
      unfold T
      repeat' first | apply dR | apply FO.maps | apply FO.echo | in_step
    have tt : ∀ n, n ∈ᵐ w → ∃! y, T n y := by
      intro n hn
      obtain ⟨p,hp⟩ := hP.total hn
      have run := ((rP n p).1 hp).2
      unfold FixedPlay at run
      have pa := (wins.2 p run.1 (run.follows wins)).2 trivial
      obtain ⟨_,m,y,pm,my,ry,ey⟩ := (pay p).1 pa
      have eq := run.opponent zf hw ho (fun e => secondOdd ez so (e.mpr trivial)) pm
      subst m
      refine ⟨y,⟨my,ry,p,hp,ey⟩,?_⟩
      rintro u ⟨mu,_,v,hv,eu⟩
      obtain rfl := hP.unique hp hv
      exact eu.unique ey zf hw hd run.1 mu my
    obtain ⟨f,hf,rf⟩ := zf.graphOf T w dt tt
    refine ⟨f,hf,?_⟩
    intro n y h
    have t := ((rf n y).1 h).2
    exact ⟨t.1,t.2.1⟩
  · exact False.elim (noChooserII zf hw hd ez so nonempty pay wins)

end IU844
