import IUCategory
import IUSplit

open Set Function Filter Topology
namespace InvariantsUniversality.ShaniFilter
noncomputable section
variable {n : ℕ}

def tr : Mat ≃ₜ Mat where
  toFun m i j := m j i
  invFun m i j := m j i
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

def flipBits : Row ≃ₜ Row where
  toFun s i := !(s i)
  invFun s i := !(s i)
  left_inv s := by funext i; simp
  right_inv s := by funext i; simp
  continuous_toFun := continuous_pi fun i => (continuous_of_discreteTopology (f := Bool.not)).comp
    (continuous_apply i)
  continuous_invFun := continuous_pi fun i => (continuous_of_discreteTopology (f := Bool.not)).comp
    (continuous_apply i)

/-- The last input is the transpose of the tail, so its rows index columns. -/
def prepend (s : Row) (T : Mat) : Mat
  | 0 => s
  | j+1 => tr T j

def rawHomeo (n : ℕ) : Row × Raw n ≃ₜ Raw n where
  toFun z := (z.2.1,z.2.2.1,prepend z.1 z.2.2.2)
  invFun z := (z.2.2 0,z.1,z.2.1,fun i j => z.2.2 (j+1) i)
  left_inv _ := rfl
  right_inv z := Prod.ext rfl (Prod.ext rfl (funext fun j => by cases j <;> rfl))
  continuous_toFun := by
    refine continuous_snd.fst.prodMk (continuous_snd.snd.fst.prodMk (continuous_pi ?_))
    rintro (_ | j)
    · exact continuous_fst
    · exact (continuous_apply j).comp (tr.continuous.comp continuous_snd.snd.snd)
  continuous_invFun := by fun_prop

/-- Split the sequence and tail columns jointly, keeping the same stream and prefix. -/
def fullSplit (n : ℕ) : Stream × Raw n ≃ₜ Stream × Raw n × Mat × Mat where
  toFun z := (z.1,(z.2.1,(splitHomeo (z.1,z.2.2.1)).2),
    (tr.prodCongr tr) (splitHomeo (z.1,z.2.2.2)).2)
  invFun w := (w.1,w.2.1.1,(splitHomeo.symm (w.1,w.2.1.2)).2,
    (splitHomeo.symm (w.1,(tr.prodCongr tr) w.2.2)).2)
  left_inv z := Prod.ext rfl (Prod.ext rfl (Prod.ext
    (congrArg (fun x : Stream × Mat => x.2) (splitHomeo.symm_apply_apply (z.1,z.2.2.1)))
    (congrArg (fun x : Stream × Mat => x.2) (splitHomeo.symm_apply_apply (z.1,z.2.2.2)))))
  right_inv w := Prod.ext rfl (Prod.ext
    (Prod.ext rfl (congrArg (fun x : Stream × Mat × Mat => x.2) (splitHomeo.apply_symm_apply (w.1,w.2.1.2))))
    (congrArg (fun x : Stream × Mat × Mat => (tr.prodCongr tr) x.2)
      (splitHomeo.apply_symm_apply (w.1,(tr.prodCongr tr) w.2.2))))
  continuous_toFun := continuous_fst.prodMk ((continuous_snd.fst.prodMk
    (splitHomeo.continuous.comp (continuous_fst.prodMk continuous_snd.snd.fst)).snd).prodMk
    ((tr.prodCongr tr).continuous.comp
      (splitHomeo.continuous.comp (continuous_fst.prodMk continuous_snd.snd.snd)).snd))
  continuous_invFun := by fun_prop

lemma restrictEq {p : P n} {a T : Mat} {s : Row} {b : Bool}
    (hd : Injective (lower n p a)) (h : {i | s i = b}.Infinite)
    {u : Row} (hu : {i | u i = false} = {i | s i = b}) :
    F (lower n p (splitM s b a)) (tr (splitM s b T)) =
      F (lower n p a) (prepend u T) := by
  obtain ⟨r,hr,he,_,eq⟩ := split_zero (M := prepend u T) hd (hu.symm ▸ h)
  have e := hr.eq_of_range_eq (Nat.nth_strictMono h)
    ((he.trans hu).trans (Nat.range_nth_of_infinite h).symm)
  subst r
  exact eq

abbrev Joint (n : ℕ) := Raw n × Mat × Mat

lemma resample {G : Set (Raw n)} (h : G ∈ residual (Raw n)) :
    ∀ᵇ z : Raw n, ∃ s : Stream, ∃ y : Raw n,
      (y.1,y.2.1,prepend s.val y.2.2) ∈ G ∧
      (y.1,y.2.1,prepend (flipBits s.val) y.2.2) ∈ G ∧
      z = (y.1,splitM s.val false y.2.1,splitM s.val true y.2.1) ∧
      (z.1,z.2.1,tr (splitM s.val false y.2.2)) ∈ G ∧
      (z.1,z.2.2,tr (splitM s.val true y.2.2)) ∈ G := by
  have hs : DenseRange (Subtype.val : Stream → Row) := by
    have hd : Dense {s : Row | Both s} := dense_of_mem_residual generic_both
    exact hd.mono (fun s hs => ⟨⟨s,hs⟩,rfl⟩)
  have inc := downGeneric (IsInducing.subtypeVal.prodMap (IsInducing.id (X := Raw n)))
    (hs.prodMap denseRange_id)
  have orig := pull (rawHomeo n)
  have neg := pull ((flipBits.prodCongr (Homeomorph.refl _)).trans (rawHomeo n))
  have both := (pull (fullSplit n).symm) (inc (inter_mem (orig h) (neg h)))
  obtain ⟨u,hu,hsec⟩ := takeGeneric (upGeneric generic_both
    (TauCeti.eventually_eventually_left_of_mem_residual both))
  let s : Stream := ⟨u,hu⟩
  let left : Joint n → Raw n := fun w => (w.1.1,w.1.2.1,w.2.1)
  let right : Joint n → Raw n := fun w => (w.1.1,w.1.2.2,w.2.2)
  have cut {f : Mat × Mat → Mat} (c : Continuous f) (o : IsOpenMap f) :
      ∀ᵇ w : Joint n, (w.1.1,f w.1.2,f w.2) ∈ G :=
    (pull (Homeomorph.prodAssoc (P n) (Mat × Mat) (Mat × Mat)))
      ((tendsto_residual_of_isOpenMap (continuous_id.prodMap (c.prodMap c))
        ((Homeomorph.refl _).isOpenMap.prodMap (o.prodMap o))) h)
  have hboth : ∀ᵇ w : Joint n, left w ∈ G ∧ right w ∈ G :=
    (cut continuous_fst isOpenMap_fst).and (cut continuous_snd isOpenMap_snd)
  filter_upwards [TauCeti.eventually_eventually_left_of_mem_residual (hsec.and hboth)] with z hz
  obtain ⟨m,hm⟩ := takeGeneric hz
  let y := (fullSplit n).symm (s,z,m)
  have eq := (fullSplit n).apply_symm_apply (s,z,m)
  have e : (z,m) = ((y.2.1,splitM s.val false y.2.2.1,splitM s.val true y.2.2.1),
      tr (splitM s.val false y.2.2.2),tr (splitM s.val true y.2.2.2)) := congrArg Prod.snd eq.symm
  refine ⟨s,y.2,hm.1.1,hm.1.2,congrArg Prod.fst e,?_⟩
  have cuts := hm.2
  change left (z,m) ∈ G ∧ right (z,m) ∈ G at cuts
  rw [e] at cuts
  rw [show z = _ from congrArg Prod.fst e]
  exact cuts

end
end InvariantsUniversality.ShaniFilter
