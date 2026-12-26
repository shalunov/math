import IU844SamplePlay
namespace IU844
universe u
variable {M : Type u} [L.Structure M]
variable {w c P b D T I A r t p u n i m j k : M} {G : M → M → M → Prop}
set_option maxHeartbeats 19000000
set_option maxRecDepth 5800

theorem PrefixEq.succ {a v : M} (h : PrefixEq p u i) (s : Succ i j)
    (mp : Graph p a) (mu : Graph u v) (pk : App p i k) (uk : App u i k) :
    PrefixEq p u j := by
  intro g hg l
  rcases (s g).1 hg with t|rfl
  · exact h g t l
  · exact ⟨fun a' => mp.unique pk a' ▸ uk,fun a' => mu.unique uk a' ▸ pk⟩

/-- The first player's n-th lottery does not depend on coordinates
assigned to the response to that same lottery. -/
theorem SamplePlay.fresh (x : SamplePlay w b D T I G r p) (y : SamplePlay w b D T I G t u)
    (src : Source w c T G) (zf : ZF M) (hw : Omega w) (hd : DoubleRun w D)
    (tb : Two b) (mt : Maps t w b) (win : Wins w A I True)
    (di : App D n i) (hm : m ∈ᵐ w) (e : SameOff w D n m r t) (pk : App p i k) :
    App u i k := by
  let Good := fun f => Sub f i → PrefixEq p u f
  have dg : PredD (fun v : Fin 1 → M => Good (v 0)) := by
    unfold Good Sub
    repeat' first | apply FO.pref | in_step
  have iw := x.1.1.domain pk
  refine x.first y zf hw win iw (hd.even zf hw di) ?_ pk
  refine zf.inductionOn hw Good dg (fun g eg _ a ha => absurd ha (eg a)) ?_ i iw (.refl i)
  intro j l hj sl ih le
  have ep := ih (sl.sub.trans le)
  obtain ⟨v,pv⟩ := x.1.1.total hj
  refine ep.succ sl x.1.1 y.1.1 pv ?_
  rcases hd.parity zf hw hj with ⟨a,aj⟩|⟨a,d,ad,sj⟩
  · exact x.first y zf hw win hj (hd.even zf hw aj) ep pv
  · have ne : ¬ a = n := by
      intro an
      subst a
      obtain rfl := hd.1.1.unique di ad
      exact zf.asymm sj.mem (le j sl.mem)
    obtain ⟨h,ph⟩ := x.1.1.total (zf.natSub hw hj d sj.mem)
    have roll := x.2.2 a d j h v ad sj ph pv
    exact x.second y zf hw src hd tb mt ad sj ep ph pv (roll.unchanged zf hw hd hm ne e)

theorem Samples.continuous (sample : Samples w c b D T I G P)
    (src : Source w c T G) (zf : ZF M) (hw : Omega w) (hd : DoubleRun w D)
    (tb : Two b) (cb : FuncSpace w b c) (win : Wins w A I True)
    (rp : App P r p) (hn : n ∈ᵐ w) :
    ∃ j, j ∈ᵐ w ∧ ∀ t u, t ∈ᵐ c → App P t u → PrefixEq r t j → PrefixEq p u n := by
  let Good := fun i => ∃ j, j ∈ᵐ w ∧
    ∀ t u, t ∈ᵐ c → App P t u → PrefixEq r t j → PrefixEq p u i
  have dg : PredD (fun v : Fin 1 → M => Good (v 0)) := by
    unfold Good
    repeat' first | apply FO.pref | in_step
  have x := sample.2 r p rp
  refine zf.indWithin hw Good dg ?_ ?_ n hn
  · intro z hz e
    exact ⟨z,hz,fun _ _ _ _ _ a ha => absurd ha (e a)⟩
  · rintro i l hi _ sl ⟨j,hj,prev⟩
    obtain ⟨k,pk⟩ := x.1.1.total hi
    rcases hd.parity zf hw hi with ⟨a,ai⟩|⟨a,d,ad,si⟩
    · refine ⟨j,hj,?_⟩
      intro t u tc tu eq
      have y := sample.2 t u tu
      have ep := prev t u tc tu eq
      exact ep.succ sl x.1.1 y.1.1 pk (x.first y zf hw win hi (hd.even zf hw ai) ep pk)
    · obtain ⟨h,ph⟩ := x.1.1.total (zf.natSub hw hi d si.mem)
      have roll := x.2.2 a d i h k ad si ph pk
      obtain ⟨j',hj',near⟩ := roll.open_read zf hw hd (hd.1.1.domain ad)
      have big : ∃ N, N ∈ᵐ w ∧ Sub j N ∧ Sub j' N := by
        rcases zf.comparable hw hj hj' with le|le
        · exact ⟨j',hj',le,.refl _⟩
        · exact ⟨j,hj,.refl _,le⟩
      obtain ⟨N,hN,le,le'⟩ := big
      refine ⟨N,hN,?_⟩
      intro t u tc tu eq
      have y := sample.2 t u tu
      have ep := prev t u tc tu (eq.shorten le)
      have uk := x.second y zf hw src hd tb ((cb t).1 tc) ad si ep ph pk (near t (eq.shorten le'))
      exact ep.succ sl x.1.1 y.1.1 pk uk

end IU844
