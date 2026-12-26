import IU844Price

namespace IU844
universe u
variable {M : Type u} [L.Structure M]
variable {w c D T S n i j k s t U V A p : M}
set_option maxHeartbeats 12500000

def MinOrZero (w z : M) (G : M → M → M → Prop) (i s k : M) : Prop :=
  (G i s k ∧ ∀ l, l ∈ᵐ w → G i s l → Sub k l) ∨
  (k = z ∧ ¬ ∃ l, l ∈ᵐ w ∧ G i s l)

theorem minTotal (zf : ZF M) (hw : Omega w) {z : M} (hz : z ∈ᵐ w)
    {G : M → M → M → Prop} (dg : Internal₃ G) (i s : M) :
    ∃! k, k ∈ᵐ w ∧ MinOrZero w z G i s k := by
  obtain ⟨X,hx⟩ := zf.sep (G i s) w (dg (FO.const _) (FO.const _) (FO.proj _))
  by_cases h : ∃ l, l ∈ᵐ w ∧ G i s l
  · obtain ⟨l,hl⟩ := h
    obtain ⟨k,hk,m⟩ := zf.minimum hw (s := X) (fun a ha => ((hx a).1 ha).1)
      ⟨l,(hx l).2 hl⟩
    have kw := (hx k).1 hk
    refine ⟨k,⟨kw.1,.inl ⟨kw.2,fun a ha ga => m a ((hx a).2 ⟨ha,ga⟩)⟩⟩,?_⟩
    rintro a ⟨ha,⟨ga,ma⟩|⟨_,n⟩⟩
    · exact zf.extSub (ma k kw.1 kw.2) (m a ((hx a).2 ⟨ha,ga⟩))
    · exact absurd ⟨l,hl⟩ n
  · refine ⟨z,⟨hz,.inr ⟨rfl,h⟩⟩,?_⟩
    rintro a ⟨ha,⟨ga,_⟩|⟨e,_⟩⟩
    · exact absurd ⟨a,ha,ga⟩ h
    · exact e

theorem Wins.counterplay (win : Wins w A S False) (zf : ZF M) (hw : Omega w)
    {G : M → M → M → Prop} (dg : Internal₃ G) :
    ∃ p, Maps p w w ∧ Follows w S p False ∧
      ∀ i s k, i ∈ᵐ w → Even w i → Maps s i w → PrefixEq s p i → App p i k →
        (∃ l, l ∈ᵐ w ∧ G i s l) → G i s k := by
  obtain ⟨z,_,hz⟩ := hw.1.1
  let R := fun i s k => (Even w i → MinOrZero w z G i s k) ∧ (¬ Even w i → App S s k)
  have dR : Internal₃ R := by
    intro α i s k hi hs hk
    unfold R MinOrZero Sub
    repeat' first | apply dg | apply FO.even | in_step
  obtain ⟨H,hH,ms⟩ := win.1
  have rule : Rule w R := by
    intro i s hi hs
    by_cases h : Even w i
    · obtain ⟨k,⟨hk,m⟩,un⟩ := minTotal zf hw hz dg i s
      exact ⟨k,⟨hk,fun _ => m,fun h' => absurd h h'⟩,fun k' r => un k' ⟨r.1,r.2.1 h⟩⟩
    · have sh := (hH s).2 ⟨i,hi,hs⟩
      obtain ⟨k,hk,un⟩ := ms.1.2 s sh
      exact ⟨k,⟨ms.2 s k sh hk,fun h' => absurd h' h,fun _ => hk⟩,fun k' r => un k' (r.2.2 h)⟩
  obtain ⟨p,r⟩ := rule.play zf hw dR
  refine ⟨p,r.1,?_,?_⟩
  · intro i hi turn s hs eq k hk
    obtain ⟨l,hl⟩ := r.1.1.total hi
    obtain rfl := ms.1.unique hk ((r.2 i s l hi hs eq hl).2 turn.mp)
    exact hl
  · intro i s k hi he hs eq hk existsGood
    rcases (r.2 i s k hi hs eq hk).1 he with h|h
    · exact h.1
    · exact absurd existsGood h.2

theorem Elicit.actual (h : Elicit w D T S n s k V)
    (zf : ZF M) (hw : Omega w) (hd : DoubleRun w D)
    (strategy : Follows w S p False) (mp : Maps p w w)
    (hi : App D n i) (hs : PrefixEq s p i) (hk : App p i k) :
    Round D T p n V := by
  obtain ⟨x,y,t,l,hx,sy,mt,et,tk,sl,dec⟩ := h
  obtain rfl := hd.1.1.unique hi hx
  have xi := hd.1.2 n i (hd.1.1.domain hi) hi
  have yw := zf.smem hw xi sy
  have ep : PrefixEq t p y := by
    intro a ha v
    rcases (sy a).1 ha with g|rfl
    · exact (et a g v).trans (hs a g v)
    · exact ⟨fun a' => mt.1.unique tk a' ▸ hk,fun a' => mp.1.unique hk a' ▸ tk⟩
  have second := iff_false_intro (hd.odd zf hw hi sy)
  exact ⟨i,y,k,l,hi,sy,hk,strategy y yw second t mt ep l sl,dec⟩

theorem Round.unique (r : Round D T p n U) (r' : Round D T p n V)
    (zf : ZF M) (hw : Omega w) (hd : DoubleRun w D) (mp : Maps p w w)
    (tb : LotteryTable w c T) : U = V := by
  obtain ⟨i,j,k,l,hi,s,hk,hl,hu⟩ := r
  obtain ⟨a,b,d,e,ha,t,hd',he,hv⟩ := r'
  obtain rfl := hd.1.1.unique hi ha
  obtain rfl := zf.succUnique s t
  obtain rfl := mp.1.unique hk hd'
  obtain rfl := mp.1.unique hl he
  have hn := hd.1.1.domain hi
  have iw := hd.1.2 n i hn hi
  have jw := zf.smem hw iw s
  exact (tb.read hn (mp.2 i k iw hk) (mp.2 j l jw hl)).unique hu hv

namespace FO
variable {α : Type} {x y z u : (α → M) → M}

theorem hull (c : M) : Internal₃ (Hull c) := by
  intro α x y z hx hy hz
  unfold Hull
  repeat' first | apply FO.pref | in_step

theorem elicit (w D T S : M) (hx : TermD x) (hy : TermD y) (hz : TermD z) (hu : TermD u) :
    PredD (fun v => Elicit w D T S (x v) (y v) (z v) (u v)) := by
  unfold Elicit
  repeat' first | apply FO.succ | apply FO.maps | apply FO.pref | apply FO.decode | in_step
end FO

def Demand (w c D T S code B h i s k : M) : Prop :=
  ∃ n a K m V, App D n i ∧ App code s a ∧ App B a K ∧ App h a m ∧
    Hull c K m V ∧ Elicit w D T S n s k V

theorem FO.demand (w c D T S code B h : M) : Internal₃ (Demand w c D T S code B h) := by
  intro α i s k hi hs hk
  unfold Demand
  repeat' first | apply FO.hull | apply FO.elicit | in_step

end IU844
