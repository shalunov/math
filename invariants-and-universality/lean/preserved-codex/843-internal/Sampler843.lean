import Gate843
open IU842
noncomputable section
namespace IU843FO
universe u
variable {V : Type u} [S : L.Structure V] {z w X m ν i j x y r a b R s : V}
set_option maxHeartbeats 3200000
set_option maxRecDepth 6200

def Rank (w X m D r R : V) := ∀ u, e u R ↔ e u D ∧ Gate w X m r u
def Draw (w X ν R a : V) :=
  ∀ k, e k a ↔ e k w ∧ ∃ j x, succ k j ∧ Band X ν R j x ∧ e k x
def Sampling (z w X m ν s : V) :=
  fn s (members X) (members X) ∧ ∀ r a, G s r a →
    ∃ R, (∀ v, cut z w v → (e v R ↔ Gate w X m r v)) ∧ Draw w X ν R a

variable (Z : ZF z w)
include Z

theorem sampler_graph (cantor : ∀ x, e x X ↔ sub x w) (m ν : V) :
    ∃ s, Sampling z w X m ν s := by
  have : Nonempty V := ⟨z⟩
  obtain ⟨D,hd⟩ := Z.namedCuts
  let P := fun r a => ∃ R, Rank w X m D r R ∧ Draw w X ν R a
  obtain ⟨s,fs,ps⟩ := Z.graph X X P (by unfold P Rank Draw; fm) (by
    intro r _
    obtain ⟨R,hR⟩ := Z.sep D (Gate w X m r) (by fm)
    obtain ⟨a,ha⟩ := Z.sep w (fun k => ∃ j x, succ k j ∧ Band X ν R j x ∧ e k x) (by fm)
    refine ⟨a,⟨(cantor a).mpr (fun k h => ((ha _).mp h).1),R,hR,ha⟩,?_⟩
    rintro b ⟨_,U,hu,hb⟩
    have e : U = R := Z.ext (fun t => (hu t).trans (hR t).symm)
    subst U
    exact Z.ext (fun t => (hb t).trans (ha t).symm))
  refine ⟨s,fs,?_⟩
  intro r a ra
  obtain ⟨_,_,R,hR,ha⟩ := (ps _ _).mp ra
  exact ⟨R,fun v hv => (hR v).trans (and_iff_right ((hd _).mpr hv)),ha⟩

theorem rank_order (lm : law z w (allY X) m)
    (hr : ∀ v, cut z w v → (e v R ↔ Gate w X m r v)) :
    ∀ u v : Mass Z, u ≤ v → e u.val R → e v.val R := by
  intro u v le uv
  obtain ⟨i,ni,lt⟩ := (gate_iff Z lm r u).mp ((hr _ u.ok).mp uv)
  exact (hr _ v.ok).mpr ((gate_iff Z lm r v).mpr ⟨i,ni,lt_of_lt_of_le lt le⟩)

theorem draw_agree (lm : law z w (allY X) m) (ln : law z w (allY X) ν)
    (hr : ∀ v, cut z w v → (e v R ↔ Gate w X m r v)) (ha : Draw w X ν R a)
    (ni : N w i) (bx : Band X ν R i x) : agrees i x a := by
  intro k ki
  have nk := Z.natSub ni _ ki
  obtain ⟨j,nj,kj⟩ := Z.next nk
  have kj' := (kj k).mpr (.inr rfl)
  constructor
  · intro kx
    have ll : sub (leftSet Z X j x) (leftSet Z X i x) := by
      intro t h
      obtain ⟨tc,p⟩ := (left_mem Z _ _ _ t).mp h
      exact (left_mem Z _ _ _ t).mpr ⟨tc,p.extend (fun a h => (kj a).mp h |>.elim
        (Z.transNat ni k ki a) (fun e => e.symm ▸ ki))⟩
    have uu : sub (rightSet Z X i x) (rightSet Z X j x) := by
      intro t h
      obtain ⟨tc,p⟩ := (right_mem Z _ _ _ t).mp h
      exact (right_mem Z _ _ _ t).mpr ⟨tc,fun q => p (q.extend (fun a h => (kj a).mp h |>.elim
        (Z.transNat ni k ki a) (fun e => e.symm ▸ ki)))⟩
    obtain ⟨l,u⟩ := (band_iff Z ln _ _ _).mp bx
    have up := rank_order Z lm hr
    exact (ha k).mpr ⟨nk,j,x,kj,(band_iff Z ln _ _ _).mpr
      ⟨mt (up _ _ (Z.massMono ln ll (lc Z _ _ _))) l,
        up _ _ (Z.massMono ln uu (rc Z _ _ _)) u⟩,kx⟩
  intro ka
  obtain ⟨_,j',y,kj'',by',ky⟩ := (ha k).mp ka
  obtain rfl := Z.uniqueSucc kj kj''
  exact (band_coherent Z ln (rank_order Z lm hr) ni nj bx by' _ ki kj').mpr ky

/-- Exact preimage, with the maximal input assigned to the all-zero path. -/
theorem draw_cylinder (cantor : ∀ x, e x X ↔ sub x w)
    (lm : law z w (allY X) m) (pn : prob z w (allY X) X ν)
    (sample : Sampling z w X m ν s) (ra : G s r a) (ni : N w i) (x : V) :
    agrees i x a ↔
      (¬ Gate w X m r (mass Z ν (leftSet Z X i x)).val ∧
        Gate w X m r (mass Z ν (rightSet Z X i x)).val) ∨
      (¬ Gate w X m r (1 : Mass Z).val ∧ agrees i x z) := by
  obtain ⟨R,hr,ha⟩ := sample.2 _ _ ra
  have up := rank_order Z lm hr
  have one := hr _ (Mass.isOne (h:=Z)).1
  have eq (x) : Band X ν R i x ↔
      ¬ Gate w X m r (mass Z ν (leftSet Z X i x)).val ∧
        Gate w X m r (mass Z ν (rightSet Z X i x)).val := by
    rw [band_iff Z pn.1,hr _ (mass Z ν _).ok,hr _ (mass Z ν _).ok]
  have empty (no : ¬e (1 : Mass Z).val R) : a = z := by
    apply Z.ext
    intro k
    refine iff_of_false ?_ (Z.empty k)
    intro ka
    obtain ⟨_,j,y,_,by',_⟩ := (ha k).mp ka
    exact no (up _ _ ((Z.massMono pn.1 (rc Z _ _ _) (.refl _)).trans (Z.massOne pn).le)
      ((band_iff Z pn.1 _ _ _).mp by').2)
  constructor
  · intro ag
    by_cases full : e (1 : Mass Z).val R
    · have low : ¬e z R := by
        intro h
        obtain ⟨i,_,lt⟩ := (gate_iff Z lm r 0).mp ((hr _ Z.zeroCut).mp h)
        exact lt.not_ge (Mass.nn _)
      obtain ⟨y,_,by'⟩ := find_band Z cantor pn low full ni
      have cut := cut_pairs Z X ni (ag.trans (draw_agree Z lm pn.1 hr ha ni by').symm)
      left
      rw [cut.1,cut.2]
      exact (eq y).mp by'
    · exact .inr ⟨mt one.mpr full,empty full ▸ ag⟩
  · rintro (band|⟨no,xz⟩)
    · exact draw_agree Z lm pn.1 hr ha ni ((eq x).mpr band)
    rw [empty (mt one.mp no)]
    exact xz
end IU843FO
