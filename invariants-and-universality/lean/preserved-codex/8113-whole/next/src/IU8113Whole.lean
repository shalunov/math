import IU8113Pieces

open IU16410 IU823FO IU821FO IU8111 Classical
noncomputable section
namespace IU8113
universe u
variable {M : Model.{u}} {F I : M.obj}
set_option maxHeartbeats 2600000
set_option maxRecDepth 4000


theorem half_positive {U : Real M} (c : Cap U 1 1) : PositiveClosed U := by
  refine ⟨1,1,?_,c⟩
  rw [pow,show (1:N M)=S 0 from rfl,stretch_s,stretch_zero,ps,p0]
  exact next _

/-- The countable table of pullbacks is fixed before b or the degree.
A cone above this one internal oracle suffices. There is no assertion
that the threshold can be lowered to the ordinary jump alone. -/
theorem random_above (ad : AD M) :
    ∃ a : Real M, ∀ b, TLe a b → ∀ y : Real M,
      (∀ U : Real M, Enumerates b U → ComputableMass b U → PositiveClosed U →
        ∃ r : Real M, M.mem r.v (degree y) ∧ ¬OpenAt U 0 r) →
      ∃ r : Real M, M.mem r.v (degree y) ∧ SchnorrRandom b r := by
  obtain ⟨m,hm,G,s⟩ := stores ad
  obtain ⟨E,e,g⟩ := rejects ad s
  obtain ⟨H,t⟩ := pull_table ad hm s
  have S' : Summable M H := fun i w => (t i w).1
  obtain ⟨c,u⟩ := aggregate ad S'
  have d : Inside (names E) := graph_exists (namesD (RV.const E) (Num.norm (V.root M)))
  have l : Inside (M:=M) clip := graph_exists (clipD (Num.norm (V.root M)))
  refine ⟨join c (join (code m) (join (code clip) (code (names E)))),fun b h y hit => ?_⟩
  have r := (join_r _ _).trans h
  have r' := (join_r _ _).trans r
  have hm' := codeRead hm ((join_l _ _).trans r)
  have hc' := codeRead l ((join_l _ _).trans r')
  obtain ⟨w,k⟩ := admissible_of_names (codeRead d ((join_r _ _).trans r'))
  obtain ⟨x,hx,v⟩ := hit E (ce_enumerates w) ((mass_iff _ _).mp k) (half_positive e)
  refine ⟨x,hx,?_⟩
  apply byContradiction
  intro no
  obtain ⟨z,p,q,f⟩ := chunks hm' hc' no
  obtain ⟨U,i,j,o,w'⟩ := u b ((join_l _ _).trans h) z p
  obtain ⟨r,hr,d'⟩ := hit U i j (half_positive o)
  obtain ⟨x',a,_,xy⟩ := (degree_spec y _).mp hx
  obtain ⟨r',a',yr,_⟩ := (degree_spec y _).mp hr
  have xr : TLe x r := by
    rw [Real.ext a,Real.ext a']
    exact xy.trans yr
  obtain ⟨n,vn⟩ := IU882.codes_cover xr
  obtain ⟨j,dj,wj⟩ := f n
  rw [← dj] at vn
  have ok : OpenAt (entry M G j) 0 r :=
    not_not.mp (fun neg => v (g j x ⟨r,vn,neg⟩))
  exact d' (w' j r ((t j (z j)).2 (q j) r ok ⟨x,vn,wj⟩))

theorem moving_to_schnorr (ad : AD M)
    (hf : IU882.Maps M (IU882.Deg M) (IU882.Deg M) F)
    (h : MovingHits M F) : MovingSR M F := by
  obtain ⟨a,p⟩ := random_above ad
  obtain ⟨c,v⟩ := h
  refine ⟨join a c,fun b l => ?_⟩
  obtain ⟨y,e⟩ := (IU882.deg_spec _).mp (hf.2 _ ((IU882.deg_spec _).mpr ⟨b,rfl⟩))
  rw [e]
  have t := v b ((join_r _ _).trans l)
  unfold HitsAt at t
  rw [e] at t
  exact p _ ((join_l _ _).trans l) _ t

/-- InvariantChoice.tex 1794–1811, inv:c:content. The same graph,
all internal events, all internal test levels and a single model.
The four equivalences form a cycle. -/
theorem images_of_martin_8_11_3 (M : Model.{u}) (ad : RawAD M)
    (F : M.obj) (hf : IU882.Maps M (IU882.Deg M) (IU882.Deg M) F) :
    ∃ U V L, IU882.Ultra M (IU882.Deg M) U ∧ IU882.Martin M U ∧
      IU882.Ultra M (IU882.Deg M) V ∧ PushLaw M F U V ∧ CoinLaw M L ∧
      (V = L ↔ FullImages M F) ∧
      (FullImages M F ↔ MovingHits M F) ∧
      (MovingHits M F ↔ MovingSR M F) ∧
      (MovingSR M F ↔ V = L) := by
  have a := (raw_ad_iff M).mp ad
  obtain ⟨U,V,L,u,m,v,p,l,e,t,_⟩ := images_of_martin_1_2_3 M ad F hf
  have q : MovingHits M F ↔ MovingSR M F :=
    ⟨moving_to_schnorr a hf, fun h => t.mp (schnorr_to_images a hf h)⟩
  exact ⟨U,V,L,u,m,v,p,l,e,t,q,(e.trans (t.trans q)).symm⟩

theorem images_of_martin_all_events (M : Model.{u}) (ad : AD M)
    (F : M.obj) (hf : IU882.Maps M (IU882.Deg M) (IU882.Deg M) F) :
    (PushCoin M F ↔ FullImages M F) ∧
    (FullImages M F ↔ MovingHits M F) ∧
    (MovingHits M F ↔ MovingSR M F) ∧
    (MovingSR M F ↔ PushCoin M F) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,q,t,_⟩ :=
    images_of_martin_8_11_3 M ((raw_ad_iff M).mpr ad) F hf
  have e := push_iff_images ad hf
  exact ⟨e,q,t,(e.trans (q.trans t)).symm⟩

/-- The content dichotomy needed here, for the actual varying degrees.
A single cone works at every internal precision, above any given lower
bound j. The zero case follows from nullity of one whole cone image. -/
theorem graph_content_dichotomy (ad : AD M)
    (hf : IU882.Maps M (IU882.Deg M) (IU882.Deg M) F) (j : Real M) :
    ∃ I, IncidenceOf M F I ∧ ∃ r : Real M, HasCut r (Delta M I) ∧
      ∃ c : Real M, TLe j c ∧ ∀ b, TLe c b → HasCut r (Content M I b) ∧
        ((¬Content M I b 0 1 ∧ HitsAt M F b ∧
          ∃ x : Real M, M.mem x.v (read M F (degree b)) ∧ SchnorrRandom b x) ∨
         ((∀ k, Content M I b k 1) ∧ ¬HitsAt M F b ∧
          ∀ x : Real M, M.mem x.v (read M F (degree b)) → ¬SchnorrRandom b x)) := by
  obtain ⟨I,i,_,r,d,⟨a,h⟩,p⟩ := graph_unit_cut ad hf
  refine ⟨I,i,r,d,?_⟩
  by_cases u : FullImages M F
  · have e := (unit_iff_images ad hf i).mpr u
    obtain ⟨c,q⟩ := moving_to_schnorr ad hf (p.mp e)
    refine ⟨join j (join a c),join_l _ _,fun b t => ?_⟩
    have v := (join_r _ _).trans t
    have w := h b ((join_l _ _).trans v)
    have n := (not_congr ((d 0 1).symm.trans (w 0 1))).mp e
    exact ⟨w,.inl ⟨n,(unit_content_iff hf i b).mp n,q _ ((join_r _ _).trans v)⟩⟩
  unfold FullImages at u
  obtain ⟨D,g⟩ := not_forall.mp u
  obtain ⟨hd,z⟩ := not_imp.mp g
  obtain ⟨y,rfl⟩ := (IU882.deg_spec _).mp hd
  rcases degree_zero_one ad (coneImage M F (degree y)) with q|q
  · exact (z (q.mono fun x => (union_iff hf _ x).mpr)).elim
  have small (k : N M) : Delta M I k 1 := by
    obtain ⟨U,l,v⟩ := fair_to_prefix q (plus k 1)
    obtain ⟨W,cap,w⟩ := prefix_cap l
    refine ⟨1,1,?_,y,W,fun b t x f => (w x).mpr (v x (not_not.mpr ?_)),cap⟩
    · rw [show (1:N M)=S 0 from rfl,stretch_s,stretch_zero,ps,p0]
      exact next _
    exact (union_iff hf _ x).mp ((M.union_spec _ _).mpr
      ⟨_,on_cone hf _ _ t,(incidence_read hf i _ _).mp f⟩)
  obtain ⟨c,l⟩ := test_for_null ad _ q
  refine ⟨join j (join a (join y c)),join_l _ _,fun b t => ?_⟩
  have v := (join_r _ _).trans t
  have v' := (join_r _ _).trans v
  have w := h b ((join_l _ _).trans v)
  have z' (k : N M) := (w k 1).mp ((d k 1).mpr (small k))
  refine ⟨w,.inr ⟨z',fun hit => (unit_content_iff hf i b).mpr hit (z' 0),fun x f =>
    l b ((join_r _ _).trans v') x ?_⟩⟩
  exact (union_iff hf _ x).mp ((M.union_spec _ _).mpr
    ⟨_,on_cone hf _ _ ((join_l _ _).trans v'),f⟩)

end IU8113
