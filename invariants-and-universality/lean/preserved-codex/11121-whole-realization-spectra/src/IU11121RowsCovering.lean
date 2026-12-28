import IU11121RowsInverse
set_option maxHeartbeats 15000000
set_option maxRecDepth 5500
open IU16410 IU16410.ZFCModel
namespace IU11121.Spectra.FreshRows
open IU11121.ProductSpace IU11121.Extension IU11121.Forcing
open IU11121.Spectra.Recursive.Fresh
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h z o m : V.obj}
variable {S T U A B C D E F I J K L X Y Z Q μ ν ρ : V.obj}
variable {W W' : ZFCModel.{0}} {R : RandomOver V W k} {R' : RandomOver V W' l}
variable {α β γ δ M : N V}

open IU11121.Spectra.Recursive
variable {A₁ B₁ C₁ x₁ y₁ v₁ : W.obj}
  {A₂ B₂ C₂ x₂ y₂ v₂ G₂ : W'.obj}


variable [Countable V.obj] (P : Data V j x b c f g)
    (A : Presentation (randomOrder V.laws P.probability)) {G : Set V.obj}
    (gen : Generic (randomOrder V.laws P.probability) G) {τ : V.obj}
local notation "𝓔" => extension A gen
local notation "ι" => check A gen

theorem incompatible_values
    (inv : ∀ {H} (h : Generic (randomOrder V.laws P.probability) H), p ∈ H →
      InverseGraph (extension A h) (h.name τ))
    (il : i ≠ l) (hi : Possible V A.carrier A.edges p τ i y r)
    (hl : Possible V A.carrier A.edges p τ l y t) : Orthogonal V g r t := by
  have mr : Positive V.toSets b g r := (A.valid r).mp hi.1
  have mt : Positive V.toSets b g t := (A.valid t).mp hl.1
  intro e cap
  by_contra ne
  obtain ⟨H,h,he⟩ := Forcing.generate (randomOrder V.laws P.probability)
    (p := e) ⟨P.cap mr.1 mt.1 cap,ne⟩
  obtain ⟨hr,ht⟩ := (filter_cap V.laws P.probability h mr.1 mt.1 cap).mp he
  have hp := h.weaker _ hr p ((A.edge r p).mp hi.2.choose_spec.2.1)
  apply il
  apply check_injective A h
  exact inv h hp _ _ _ ((possible_truth A h hp).mp ⟨_,hr,hi⟩)
    ((possible_truth A h hp).mp ⟨_,ht,hl⟩)

theorem cardinal_cover (cw : V.InfiniteCard w)
    (sm : (𝓔).AtMost (ι I) (ι w)) : V.AtMost I w := by
  obtain ⟨a,ma,inj⟩ := sm
  obtain ⟨τ,rfl⟩ := as_name gen a
  obtain ⟨p,gp,inv⟩ := inverse_condition A gen (τ := τ) (reverse_graph ma inj)
  obtain ⟨r,hr⟩ := V.relate w I (push A.carrier (push A.edges (push p (V.env τ))))
    (fun z => ∃ d, Possible V (z 2) (z 3) (z 4) (z 5) (z 1) (z 0) d)
    (D.some (dPossible V 6 7 8 9 2 1 0))
  apply cover_bound (r := r) cw (V.refl_bound w)
  · intro i mi
    obtain ⟨my,e⟩ := ma.2 (ι i) ((old_iff A gen _ _).mpr mi)
    obtain ⟨y,hy,eq⟩ := (old_members A gen _ _).mp my
    have e' : (𝓔).atPair (gen.name τ) (ι i) (ι y) :=
      Eq.ndrec (motive := fun z => (𝓔).atPair (gen.name τ) (ι i) z) e eq.symm
    obtain ⟨d,_,hd⟩ := (possible_truth A gen gp).mpr e'
    exact ⟨y,hy,(hr.2 _ _ hy mi).mpr ⟨d,hd⟩⟩
  intro y my T ht
  obtain ⟨u,hu⟩ := V.relate T A.carrier
    (push A.carrier (push A.edges (push p (push τ (V.env y)))))
    (fun z => Possible V (z 2) (z 3) (z 4) (z 5) (z 0) (z 6) (z 1))
    (dPossible V 5 6 7 8 0 9 1)
  have read (i d) (mi : V.mem i T) (e : V.atPair u i d) :
      Possible V A.carrier A.edges p τ i y d := by
    obtain ⟨a,b,_,mb,eq⟩ := hu.1 _ e
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) eq
    exact (hu.2 _ _ mi mb).mp e
  refine ZFCModel.trans (sparse_fibres (u := u) P ?_ ?_) (small_omega cw)
  · intro i h
    obtain ⟨mi,hit⟩ := (ht i).mp h
    obtain ⟨d,hd⟩ := (hr.2 _ _ my mi).mp hit
    exact ⟨d,(hu.2 i d h hd.1).mpr hd,(A.valid _).mp hd.1⟩
  intro i l mi ml il d t ed et
  exact incompatible_values P A @inv il (read _ _ mi ed) (read _ _ ml et)

end
end IU11121.Spectra.FreshRows
