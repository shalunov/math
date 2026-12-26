import IU841Refinement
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


theorem mesh (h : d.Inputs K) (l : d.law (allY X) L) (ff : fn (el X) d.num f) :
    ∃ m : NatI h.zf → Money h.zf, Monotone m ∧ tracked h.zf m ∧
      ∀ (n : NatI h.zf) (u v : NatI h.zf → Money h.zf),
        Layers h X L f n u → Sums h.zf u v → m n = approx h n v := by
  have total (i : M) (ni : E i d.w) : ∃! x, d.lower X L f i x := by
    let n : NatI h.zf := ⟨i,ni⟩
    obtain ⟨u,p⟩ := layers h l f n
    obtain ⟨v,q⟩ := sumsExist h.zf p.trace
    obtain ⟨x,mx,ux⟩ := matchBack h (approx h n v).ok
    exact ⟨x,lowerAt p q mx,fun _ lo => ux _ (lowerValue p q l lo)⟩
  obtain ⟨r,fr,er⟩ := collect h.zf d.w d.num (d.lower X L f)
    (fun hi hx => Form.lowerDef {d with C := X} L (Form.param f) hi hx) total
    (fun _ _ _ lo => lo.1)
  obtain ⟨s,c⟩ := toCuts h (IU842.named.ofSet d.w) fr
  let z := zf842 h.zf
  let m (i : NatI h.zf) := IU842.mass z s i.val
  have atM (i : NatI h.zf) : ap s i.val (m i).val := by
    unfold m IU842.mass
    obtain ⟨a,⟨ca,ia⟩,_⟩ := c.cut.2 _ i.nat
    have ex : ∃ b : Money h.zf, IU842.G s i.val b.val := ⟨⟨a,ca⟩,ia⟩
    simp only [dite_eq_left ex]
    exact ex.choose_spec
  have ev (n : NatI h.zf) (u v : NatI h.zf → Money h.zf)
      (p : Layers h X L f n u) (q : Sums h.zf u v) : m n = approx h n v := by
    obtain ⟨x,⟨nx,ix⟩,_⟩ := fr.2 _ n.nat
    exact Mass.ext ((matchExists h nx).unique (c.matchAt ix (atM n))
      (lowerValue p q l ((er _ _).mp ix).2))
  have tm : tracked h.zf m := ⟨s,fn842.mpr c.cut,atM⟩
  refine ⟨m,?_,tm,ev⟩
  intro i j ij
  refine trackedTail h.zf tm i ?_ j ij
  intro k _
  obtain ⟨u,p⟩ := layers h l f k
  obtain ⟨v,q⟩ := sumsExist h.zf p.trace
  obtain ⟨w,r⟩ := layers h l f k.next
  obtain ⟨z',s'⟩ := sumsExist h.zf r.trace
  rw [ev _ _ _ p q,ev _ _ _ r s']
  exact refineStep l ff p q r s'

theorem valueLeLate (h : d.Inputs K) (l : d.law (allY X) L) (ff : fn (el X) d.num f)
    (val : Value d X L f r) {a b : Money h.zf} (ma : matchCut d r a.val)
    (late : ∀ j : NatI h.zf, ∀ (n : NatI h.zf) (u v : NatI h.zf → Money h.zf),
      j ≤ n → Layers h X L f n u → Sums h.zf u v → approx h n v ≤ b + j.fee) :
    a ≤ b := by
  obtain ⟨m,mono,_,ev⟩ := mesh h l ff
  apply valueLe h l val ma
  intro n u v p q
  apply NN.squeeze
  intro j
  obtain ⟨w,s⟩ := layers h l f (max n j)
  obtain ⟨z,t⟩ := sumsExist h.zf s.trace
  rw [← ev _ _ _ p q]
  apply (mono (le_max_left n j)).trans
  rw [ev _ _ _ s t]
  exact late j _ _ _ (le_max_right _ _) s t
end
end IU841.Link
