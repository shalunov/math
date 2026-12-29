import RR.ModelCubeStage
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace RR.Internal.Cubical
universe u
variable {M : Model.{u}}
open Classical Computes Listing Consumer Chart
set_option maxHeartbeats 4500000
set_option maxRecDepth 5500

variable {Γ : Type u} {A : Ctx M Γ} {i j k : Γ → N M}
variable {m n x y z w a b c h d l r s t p q : N M} {P Q : N M → Prop}
variable {F G : N M → N M → Prop} {f g : Fn M}


open Rounding
variable {u₀ v₀ k₀ i₀ : N M}

def depth (n : N M) := plus n (stepSize n)
def digitAt (f : Fn M) (n j : N M) :=
  down (depth n) (stretch (value f n (instanceAt f n) (lo j)) (hi j))

theorem digit_def (v : Inside f) : GridFamily (digitAt f) := by
  intro Γ A i a
  have j := Num.norm (V.last A)
  have b := (FnV.fixed (instance_inside v)).call a
  exact downD ((a.add (stepSizeD a)).up)
    (stretchD (valueD v a.up b.up j.lo) j.hi)

theorem value_inside (v : Inside f) (n z i : N M) :
    Inside (fun t => stageMap f n (cp (look z t) i)) :=
  graph_exists ((FnV.fixed (stage_inside v n)).call
    (((Num.const _).look (Num.norm (V.root _))).cp (Num.const _)))

theorem value_cap (v : Inside f) (r : totalBox f) (s : Stage f n z) (h : a < n) :
    value f n z a ≤ pow (depth n) := by
  rw [depth,pow,stretch_assoc,← times_pow,times_comm]
  exact sum_sub (value_inside v _ _ _) (const_in _) (fun t u => r _ _ (s.1 t u) a h)

theorem digit_cap (v : Inside f) (r : totalBox f) (n i p : N M) (h : i < n) :
    digitAt f n (cp i p) ≤ pow p := by
  rw [digitAt,lo_cp,hi_cp]
  apply cancel_stretch (n:=depth n)
  rw [scaled_pow p]
  exact ll (down_spec _ _).1 (stretch_mono _ (value_cap v r (stage_spec v r n) h))

def intervals (f : Fn M) (i : N M) := cp (f i) (S (f i))

def Enclosed (g : Fn M) (i p x k : N M) :=
  stretch (lo (g (cp i p))) k ≤ stretch x p ∧ stretch x p ≤ stretch (hi (g (cp i p))) k

def FixedPoint (f g : Fn M) :=
  Brackets g ∧ Cube g ∧ ∀ l b, ∃ n z, b ≤ n ∧ l ≤ n ∧ Stage f n z ∧
    ∀ i p, i < l → p < l → Enclosed g i p (value f n z i) (depth n)

theorem intervals_in (v : Inside f) : Inside (intervals f) := by
  have a := (FnV.fixed v).call (Num.norm (V.root M))
  exact graph_exists (a.cp a.s)

theorem agree_enclosure (v : g (cp a p) = digitAt f n (cp a p)) :
    Enclosed (intervals g) a p (value f n (instanceAt f n) a) (depth n) := by
  rw [Enclosed,intervals,lo_cp,hi_cp,v,digitAt,lo_cp,hi_cp]
  exact ⟨(down_spec _ _).1,.inr (down_spec _ _).2⟩

theorem two_enclosures (u : Enclosed g a p x k₀) (v : Enclosed g a q x k₀) :
    stretch (lo (g (cp a p))) q ≤ stretch (hi (g (cp a q))) p := by
  apply cancel_stretch (n:=k₀)
  rw [stretch_swap,stretch_swap _ p]
  apply ll (stretch_mono _ u.1)
  rw [stretch_swap]
  exact stretch_mono _ v.2

/-- Internal multivalued fixed point in the countable cube. At every scale
there are arbitrarily late stages where the averages of one common list
of responses are simultaneously in the prescribed brackets. -/
theorem cube_fixed_point (v : Inside f) (r : totalBox f) :
    ∃ g, FixedPoint f g ∧ Coordinates (record g) := by
  obtain ⟨g,a,t⟩ := compact_digits (Y:=digitAt f) (digit_def v) (digit_cap v r)
  have b : Brackets (intervals g) := by
    refine ⟨intervals_in a,fun i n => ?_,fun i n m => ?_⟩
    · rw [intervals,hi_cp,lo_cp];exact refl _
    let l := S (plus i (plus n m))
    obtain ⟨_,_,_,e⟩ := t l 0
    have h : i < l := ltS.mpr (leP _ _)
    exact two_enclosures
      (agree_enclosure (e i n h (ltS.mpr (ll (leP _ _) (leQ _ _)))))
      (agree_enclosure (e i m h (ltS.mpr (ll (leQ _ _) (leQ _ _)))))
  refine ⟨intervals g,⟨b,fun i p => ?_,fun l u => ?_⟩,coordinates b⟩
  · obtain ⟨n,_,q,e⟩ := t (S (plus i p)) 0
    rw [intervals,lo_cp,e i p (ltS.mpr (leP _ _)) (ltS.mpr (leQ _ _))]
    exact digit_cap v r _ _ _ (tll (ltS.mpr (leP _ _)) q)
  obtain ⟨n,p,q,e⟩ := t l u
  exact ⟨n,_,p,q,stage_spec v r n,fun i j h u => agree_enclosure (e i j h u)⟩

end RR.Internal.Cubical
