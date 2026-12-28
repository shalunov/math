import IU13BNativeMSSmallIntersection

namespace IU13B1.Large
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU13B2.Dyadic.InternalTree.Loom
variable {M : ZFCModel.{0}}

theorem finite_section_diagonal {k U n A F : M.obj}
    (hU : Ultra M k U) (norm : NormalMeasure M k U) (hk : M.Ordinal k)
    (hω : M.mem M.omega k) (nw : M.mem n M.omega)
    (af : ∀ a, M.mem a A → M.Map a n k) (fm : M.Map F A U) :
    ∃ H, M.mem H U ∧ ∀ a b, M.mem a A → M.mem b H →
      (∀ i, M.mem i n → M.mem (M.app a i) b) → M.mem b (M.app F a) := by
  let bounded := fun a d => ∀ i x, M.mem i n → M.atPair a i x → x = d ∨ M.mem x d
  obtain ⟨R,r⟩ := M.relate k U (push A (push n (M.env F)))
    (fun s => ∀ a, M.mem a (s 2) →
      (∀ i x, M.mem i (s 3) → M.atPair a i x → x = s 0 ∨ M.mem x (s 0)) →
      ∀ b, M.mem b (s 1) → ∃ B, M.atPair (s 4) a B ∧ M.mem b B) (by sets16410)
  change M.Rel k U R (fun d Y => ∀ a, M.mem a A → bounded a d →
    ∀ b, M.mem b Y → ∃ B, M.atPair F a B ∧ M.mem b B) at r
  obtain ⟨G,gm,gr⟩ := select r (by
    intro d dk
    obtain ⟨C,hC⟩ := M.cut A (push n (M.env d))
      (fun s => ∀ i x, M.mem i (s 1) → M.atPair (s 0) i x → x = s 2 ∨ M.mem x (s 2))
      (by sets16410)
    change ∀ a, M.mem a C ↔ M.mem a A ∧ bounded a d at hC
    obtain ⟨g,gk,dg⟩ := measure_bound_has_later hU hk dk
    obtain ⟨V,hV⟩ := M.map_space n g
    have sCV : M.sub C V := by
      intro a ca
      obtain ⟨aA,p⟩ := (hC _).mp ca
      have m := af _ aA
      refine (hV _).mpr ⟨m.1,fun i hi => ⟨?_,(m.2 _ hi).2⟩⟩
      exact (p _ _ hi (m.2 _ hi).2).elim
        (fun e => e.symm ▸ dg) (fun e => hk.2.1 _ gk _ dg _ e)
    have cs : Small M k C := by
      obtain ⟨j,jk,jb⟩ := all_finite_words_small hk hω ⟨g,gk,M.refl_bound _⟩ _ nw _ hV
      exact ⟨j,jk,IU16410.ZFCModel.trans (sub_bound sCV) jb⟩
    obtain ⟨F',fr⟩ := M.relate C U (M.env F) (fun s => M.atPair (s 2) (s 0) (s 1))
      (by sets16410)
    change M.Rel C U F' (M.atPair F) at fr
    obtain ⟨f'm,read⟩ := fr.map (by
      intro a ha
      have p := fm.2 _ ((hC _).mp ha).1
      exact ⟨_,p.1,p.2,fun _ _ h => (map_at fm h).symm⟩)
    obtain ⟨Y,hY,p⟩ := small_family_intersection hU cs f'm
    exact ⟨Y,hY,fun a ha bnd b bY => by
      have ca := (hC _).mpr ⟨ha,bnd⟩
      exact ⟨_,read _ ca,p _ ca _ bY⟩⟩)
  obtain ⟨S,hS,sd⟩ := normal_measure_diagonal hU norm hk hω gm
  obtain ⟨P,hP,pn⟩ := ultra_tail hU hk hω
  obtain ⟨H,hH,hs,hp⟩ := hU.inter _ _ hS hP
  refine ⟨H,hH,fun a b ha hb ba => ?_⟩
  have bw := hU.sets _ hH _ hb
  have bo : M.Ordinal b := ord_mem hk bw
  have be : M.mem M.empty b := by
    have ew := M.laws.infinity.1.1
    have ek := hk.1 _ hω _ ew
    rcases hk.2.2 _ _ ek bw with e|e|e
    · exact (pn _ (hp _ hb) (e ▸ ew)).elim
    · exact e
    · exact (pn _ (hp _ hb) (M.omega_ord.1 _ ew _ e)).elim
  have am := af _ ha
  have ab : M.Map a n b := ⟨am.1,fun i hi => ⟨ba _ hi,(am.2 _ hi).2⟩⟩
  obtain ⟨d,db,bd⟩ := finite_word_max_below bo ⟨M.empty,be⟩ _ nw _ ab
  have dk := hk.1 _ bw _ db
  have bG := sd _ (hs _ hb) _ db
  obtain ⟨B,fB,bb⟩ := gr _ dk _ ha (fun i x hi ax => map_at am ax ▸ bd _ hi) _ bG
  exact (map_at fm fB).symm ▸ bb

end IU13B1.Large
