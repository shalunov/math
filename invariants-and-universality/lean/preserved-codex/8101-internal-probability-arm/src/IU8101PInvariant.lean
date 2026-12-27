import IU8101PCoordinate
open IU16410 IU823FO IU8111 Classical
open IU862.Native.Arithmetic IU862.Native.Iteration IU862.Native.Iteration.Raw
open IU862.Native.Bridge
noncomputable section
namespace IU8101.FO.Probability
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option maxHeartbeats 4200000
set_option maxRecDepth 6100

variable {X Dm C R E K μ ν ξ ζ U : M.obj}

def Preserved (M : Model.{u}) (Y F U : M.obj) :=
  ∀ x y, M.mem x Y → M.mem y Y → M.atPair F x y → (M.mem x U ↔ M.mem y U)

def RowErgodic (M : Model.{u}) (X Dm E μ : M.obj) (i : N M) :=
  ∀ U, Event (space M (read M X i.v) (read M Dm i.v)) U →
    Preserved M (read M X i.v) (read M E i.v) U →
    read M (read M μ i.v) U = M.empty ∨
    read M (read M μ i.v) (ClopenDiff M (read M X i.v) U) = M.empty

def Localized (M : Model.{u}) (X E K U : M.obj) (n : N M) :=
  ∀ x y, M.mem x (Part M X M.omega) → M.mem y (Part M X M.omega) →
    (∀ i : N M, i < n → M.mem i.v K → M.atPair (read M E i.v) (read M x i.v) (read M y i.v)) →
    (M.mem x U ↔ M.mem y U)

def ZeroOneBlock (M : Model.{u}) (X Dm E K ν : M.obj) (n : N M) :=
  ∀ U, Event (piChart M X Dm M.omega) U → Localized M X E K U n →
    read M ν U = M.empty ∨ read M ν U = CutOne M

theorem zeroOneD (X Dm E K ν : M.obj) {i : Γ → N M} (v : Num A i) :
    D A (fun z => ZeroOneBlock M X Dm E K ν (i z)) := by
  apply D.all
  apply D.imp (eventD _ _ _ (V.last _))
  apply D.imp
  · unfold Localized Sets.atPair
    fo
  have b := (V.const ν).rd (V.last A)
  exact (b.eq (V.const _)).or (b.eq (V.const _))

theorem localized_earlier {i : N M} (l : Localized M X E K U (S i)) (y : ¬ M.mem i.v K) :
    Localized M X E K U i := by
  intro x z hx hz g
  apply l x z hx hz
  intro j b k
  rcases ltS.mp b with rfl|u
  · exact (y k).elim
  exact g _ u k

theorem localized_diff {i : N M} (l : Localized M X E K U i) :
    Localized M X E K (ClopenDiff M (Part M X M.omega) U) i := by
  intro x z hx hz g
  rw [clopenDiff_spec,clopenDiff_spec,and_iff_right hx,and_iff_right hz,l x z hx hz g]

theorem localized_heads (c : CBER M X Dm C R E) {i : N M}
    (t : ProductLaw M X Dm μ (single i) ζ) (e : Event (piChart M X Dm M.omega) U)
    (l : Localized M X E K U (S i)) :
    Localized M X E K (cylinder M X (others i) (positiveHeads M X (others i) (single i) ζ U)) i := by
  have a := others_split i
  have v := (section_law_graph c.codes a t.1 e).2.2
  intro x y hx hy g
  have b := rest_mem a.1 hx
  have d := rest_mem a.1 hy
  rw [cylinder,back_spec (rest_internal _ _),back_spec (rest_internal _ _),
    and_iff_right hx,and_iff_right hy,v,v,and_iff_right b,and_iff_right d]
  have q : sectionAt M X (others i) (single i) U (rest M (others i) x) =
      sectionAt M X (others i) (single i) U (rest M (others i) y) := by
    apply M.ext
    intro z
    rw [section_spec,section_spec]
    apply and_congr_right
    intro hz
    apply l _ _ (join_product a b hz).1 (join_product a d hz).1
    intro j k u
    rw [(patch_spec _ _ _ _).2 _ j.ok,(patch_spec _ _ _ _).2 _ j.ok]
    by_cases hj : M.mem j.v (others i)
    · rw [ite_eq_left hj,ite_eq_left hj,(rest_spec _ _ _).2 _ hj,(rest_spec _ _ _).2 _ hj]
      rcases ltS.mp k with rfl|y'
      · exact (((others_spec _ _).mp hj).2 rfl).elim
      exact g _ y' u
    rw [ite_eq_right hj,ite_eq_right hj]
    exact (c.family.2.2 _ j.ok).1 _ (((mem_part _ _ _ _).mp hz).2 _ ((a.2 _).mpr ⟨j.ok,hj⟩))
  rw [q]

theorem single_invariant (c : CBER M X Dm C R E) {i : N M}
    (l : Localized M X E K U (S i)) {x : M.obj} (hx : M.mem x (Part M X (others i))) :
    Preserved M (read M X i.v) (read M E i.v)
      (back M (read M X i.v) (tuple i) (sectionAt M X (others i) (single i) U x)) := by
  intro y z hy hz h
  have a := others_split i
  have b := tuple_mem i hy
  have d := tuple_mem i hz
  have v : Internal M (tuple i) := (singletonChart X Dm i).defn
  rw [back_spec v,back_spec v,section_spec,section_spec,and_iff_right hy,and_iff_right hz,
    and_iff_right b,and_iff_right d]
  apply l _ _ (join_product a hx b).1 (join_product a hx d).1
  intro j _ _
  rw [(patch_spec _ _ _ _).2 _ j.ok,(patch_spec _ _ _ _).2 _ j.ok]
  by_cases hj : M.mem j.v (others i)
  · rw [ite_eq_left hj,ite_eq_left hj]
    exact (c.family.2.2 _ j.ok).1 _ (((mem_part _ _ _ _).mp hx).2 _ hj)
  have q := (single_spec i _).mp ((a.2 _).mpr ⟨j.ok,hj⟩)
  rwa [ite_eq_right hj,ite_eq_right hj,q,(tuple_spec _ _).2,(tuple_spec _ _).2]

theorem invariant_single_zero (ad : AD M) (c : CBER M X Dm C R E)
    (s : Supplied M X Dm μ) (m : ProductLaw M X Dm μ M.omega ν)
    {i : N M} (r : RowErgodic M X Dm E μ i)
    (h : ProductLaw M X Dm μ (others i) ξ) (t : ProductLaw M X Dm μ (single i) ζ)
    (e : Event (piChart M X Dm M.omega) U) (l : Localized M X E K U (S i))
    {x : M.obj} (hx : M.mem x (Part M X (others i))) :
    read M ζ (sectionAt M X (others i) (single i) U x) = M.empty ∨
    read M ζ (sectionAt M X (others i) (single i) (ClopenDiff M (Part M X M.omega) U) x) = M.empty := by
  have a := others_split i
  have v : Internal M (tuple i) := (singletonChart X Dm i).defn
  have b := section_event c.codes a e hx
  have d := section_event c.codes a (diff_event (whole_event _ _ _) e) hx
  rw [single_value ad c.codes s m i h t b,single_value ad c.codes s m i h t d]
  have q : back M (read M X i.v) (tuple i)
      (sectionAt M X (others i) (single i) (ClopenDiff M (Part M X M.omega) U) x) =
      ClopenDiff M (read M X i.v) (back M (read M X i.v) (tuple i) (sectionAt M X (others i) (single i) U x)) := by
    apply M.ext
    intro z
    rw [back_spec v,clopenDiff_spec,back_spec v,section_diff,section_top a hx,clopenDiff_spec]
    exact and_congr_right fun u => by rw [and_iff_right u,and_iff_right (tuple_mem i u)]
  rw [q]
  exact r _ (single_event i b) (single_invariant c l hx)

end IU8101.FO.Probability
