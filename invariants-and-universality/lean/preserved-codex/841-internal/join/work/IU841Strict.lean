import IU841Separation
open FirstOrder FirstOrder.Language
namespace IU841.Link
universe u
variable {M : Type u} [Language.graph.Structure M] {d : Data M} {K : M}

open IU842 (NN Mass Q)
noncomputable section
variable {x y r : M}


open IU842 (allY)
variable {f g s X L m a : M}

open Data (layer)
variable {h : d.Inputs K} {n : NatI h.zf} {u v : NatI h.zf → Money h.zf}


theorem exactSup (h : d.Inputs K) (l : d.law (allY X) L) (vx : Value d X L f x)
    {a b : Money h.zf} (ax : matchCut d x a.val)
    (upper : ∀ (i : NatI h.zf) (u v : NatI h.zf → Money h.zf),
      Layers h X L f i u → Sums h.zf u v → approx h i v + b ≤ a) : b = 0 := by
  obtain ⟨u,p⟩ := layers h l f 0
  obtain ⟨v,q⟩ := sumsExist h.zf p.trace
  have ba := (le_add_of_nonneg_left (Mass.nn _)).trans (upper _ _ _ p q)
  obtain ⟨c,e⟩ := cashSub h.zf b a ba
  have ac : a ≤ c := valueLe h l vx ax (by
    intro i u' v' p' q'
    have bound := upper i u' v' p' q'
    rw [← e,add_comm _ b] at bound
    exact le_of_add_le_add_left bound)
  rw [← e] at ac
  exact le_antisymm (le_of_add_le_add_right (ac.trans (zero_add c).ge)) (Mass.nn _)

theorem strictLayerNull (h : d.Inputs K) (pl : d.prob X L)
    (ff : fn (el X) d.num f) (fg : fn (el X) d.num g)
    (vx : Value d X L f x) (vy : Value d X L g y) (yx : le y x)
    (point : ∀ x a b, ap f x a → ap g x b → le a b)
    (unit : ∀ x b, ap g x b → le b d.I)
    (n k : NatI h.zf) : read L (separated f g n.val k.val) d.O := by
  have : Nonempty M := ⟨d.z⟩
  have z := zf842 h.zf
  obtain ⟨S,es⟩ := z.sep X (separated f g n.val k.val) (by fm)
  have spec' : spec S (separated f g n.val k.val) := fun _ =>
    (es _).trans ⟨And.right,fun e => ⟨(apTyped ff.1
      e.choose_spec.choose_spec.choose_spec.choose_spec.1).1,e⟩⟩
  refine ⟨S,spec',?_⟩
  by_cases ne : S = d.z
  · exact ne ▸ pl.1.2.1
  obtain ⟨t,ts⟩ := z.inhabited ne
  have kt : k.next ≤ Dn h n := by
    have e := (spec' t).mp ts
    have cp := e
    obtain ⟨a,b,_,_,tf,tg,_⟩ := cp
    have kn := (separatedIff h ff fg n k tf tg).mp e
    exact (NN.nextLe kn.2).trans (unit _ _ tg _ _ _
      (digitAt h.zf (apTyped fg.1 tg).2.1 n) (digitAt h.zf h.unitCode.1.1 n))
  obtain ⟨r,⟨nr,sr⟩,_⟩ := pl.1.1.2 S (fun t st => ((es t).mp st).1)
  obtain ⟨a,fa⟩ := realize h vx.1
  obtain ⟨b,fb⟩ := realize h vy.1
  obtain ⟨c,fc⟩ := realize h nr
  have mx : matchCut d x a.val := (matchIff h).mpr ⟨vx.1,a.ok,fa⟩
  have my : matchCut d y b.val := (matchIff h).mpr ⟨vy.1,b.ok,fb⟩
  have mr : matchCut d r c.val := (matchIff h).mpr ⟨nr,c.ok,fc⟩
  have ba : b ≤ a := (matchOrder h my mx).mp yx
  obtain ⟨F,mono,_,ev⟩ := mesh h pl.1 ff
  have cz : c.divN (denomPos h n) = 0 := by
    apply exactSup h pl.1 vx mx
    intro m u v p s
    obtain ⟨u',p'⟩ := layers h pl.1 f (n+m)
    obtain ⟨v',s'⟩ := sumsExist h.zf p'.trace
    obtain ⟨w,q⟩ := layers h pl.1 g (n+m)
    obtain ⟨z,t⟩ := sumsExist h.zf q.trace
    have inc := pointLayer h ff fg point (n+m)
    have e := blockGain (h := h) s' t n m k c kt
      (fun i => layerSub pl.1 p' q i i (inc i))
      (fun i ki ik => layerGain pl.1 p' q i (inc i) sr mr
        (fun x sx => finerSeparation h ff fg n k m i ki ik ((spec' _).mp sx)))
    apply le_trans _ (e.trans ((approxLe q t vy my).trans ba))
    rw [← ev _ _ _ p s,← ev _ _ _ p' s']
    exact add_le_add (mono (le_add_of_nonneg_left (NN.nonneg n))) le_rfl
  rw [(Mass.divZeroIff c _).mp cz] at mr
  exact (matchBack h (matchZero h).2.1).unique mr (matchZero h) ▸ sr

theorem valueMono (h : d.Inputs K) (l : d.law (allY X) L)
    (ff : fn (el X) d.num f) (fg : fn (el X) d.num g)
    (vx : Value d X L f x) (vy : Value d X L g y)
    (point : ∀ x a b, ap f x a → ap g x b → le a b) : le x y := by
  obtain ⟨a,fa⟩ := realize h vx.1
  obtain ⟨b,fb⟩ := realize h vy.1
  have mx : matchCut d x a.val := (matchIff h).mpr ⟨vx.1,a.ok,fa⟩
  have my : matchCut d y b.val := (matchIff h).mpr ⟨vy.1,b.ok,fb⟩
  apply (valLe h fa fb).mpr
  apply valueLe h l vx mx
  intro n u v p s
  obtain ⟨w,q⟩ := layers h l g n
  obtain ⟨z,t⟩ := sumsExist h.zf q.trace
  apply le_trans _ (approxLe q t vy my)
  exact Mass.divMono _ (sumLe s t _ (fun i _ =>
    layerSub l p q i i (pointLayer h ff fg point n i)))
end
end IU841.Link
