import IU11121Projection
set_option maxHeartbeats 9000000
set_option maxRecDepth 3500
open IU16410 IU16410.ZFCModel
namespace IU11121.ProductSpace
open IU11121.Extension (Controls)
open IU11121.Forcing (Intersection intersection)
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h z o m : V.obj}
variable {A B C D E F K L M : N V}

def Slots (V : ZFCModel.{0}) (u v h w : V.obj) :=
  ∀ t, V.mem t w ↔ V.mem t u ∨ ∃ z, V.mem z v ∧ V.app h z = t

def Away (V : ZFCModel.{0}) (h i u : V.obj) :=
  ∀ z, V.mem z i → ¬ V.mem (V.app h z) u

theorem join_slots (uj : FiniteSubset V.toSets u j) (vi : FiniteSubset V.toSets v i)
    (mh : V.Map h i j) (ih : V.InjOn h i) :
    ∃ w, FiniteSubset V.toSets w j ∧ Slots V u v h w := by
  obtain ⟨l,eq,rel⟩ := bij_image (V := V) mh ih vi.1
  obtain ⟨w,un⟩ := union_set V u l
  have fin := finite_union uj.2 (finite_of_bound (V := V) (sym_bound eq) vi.2) un
  refine ⟨w,⟨?_,fin⟩,fun t => (un t).trans (or_congr_right (rel t))⟩
  intro t ht
  rcases (un t).mp ht with hu|hl
  · exact uj.1 _ hu
  obtain ⟨z,hz,rfl⟩ := (rel t).mp hl
  exact (mh.2 _ (vi.1 _ hz)).1

theorem Slots.left (sw : Slots V u v h w) : V.sub u w :=
  fun _ hz => (sw _).mpr (.inl hz)

theorem Slots.right (sw : Slots V u v h w) (z) (hz : V.mem z v) : V.mem (V.app h z) w :=
  (sw _).mpr (.inr ⟨z,hz,rfl⟩)

theorem fuse_slots (vi : V.sub v i) (mh : V.Map h i j) (ih : V.InjOn h i)
    (sw : Slots V u v h w) (dis : Away V h i u)
    (ma : V.Map a u V.two) (md : V.Map d v V.two) :
    ∃ t, V.Map t w V.two ∧ V.sub a t ∧ Copies V h t v d := by
  obtain ⟨R,hR⟩ := V.relate w V.two (push a (push h (V.env d)))
    (fun z => V.atPair (z 2) (z 0) (z 1) ∨
      ∃ l, V.atPair (z 3) l (z 0) ∧ V.atPair (z 4) l (z 1)) (by sets16410)
  obtain ⟨t,mt,val⟩ := select hR (by
    intro z hz
    rcases (sw _).mp hz with hu|⟨l,hl,rfl⟩
    · exact ⟨_,(ma.2 _ hu).1,.inl (ma.2 _ hu).2⟩
    exact ⟨_,(md.2 _ hl).1,.inr ⟨l,(mh.2 _ (vi _ hl)).2,(md.2 _ hl).2⟩⟩)
  refine ⟨t,mt,(graph_sub (V := V) ma mt sw.left).mpr ?_,(copies_iff mh mt md vi sw.right).mpr ?_⟩
  · intro z hz
    rcases val _ (sw.left _ hz) with q|⟨l,hl,_⟩
    · exact (map_at ma q).symm
    exact (dis _ (pair_domain mh hl).1 ((map_at mh hl).symm ▸ hz)).elim
  intro z hz
  rcases val _ (sw.right _ hz) with q|⟨l,hl,r⟩
  · exact (dis _ (vi _ hz) (pair_domain ma q).1).elim
  obtain rfl := ih _ _ (pair_domain mh hl).1 (vi _ hz) (map_at mh hl)
  exact map_at md r

theorem view_field (sx : Space V j x) (sy : Space V i y) (mh : V.Map h i j) (ih : V.InjOn h i)
    (mp : V.Map p x y) (rp : View V x i h p) (pre : Pre V.toSets x p d t)
    (hd : Local V i y d) : Local V j x t := by
  obtain ⟨_,v,fv,dep⟩ := hd
  obtain ⟨w,wj,sw⟩ := join_slots (finite_zero V j) fv mh ih
  exact ⟨fun z hz => ((pre _).mp hz).1,w,wj,view_support sx sy mh mp rp pre fv.1 dep wj.1 sw.right⟩

theorem view_meas (ax : Algebra V j x b) (ay : Algebra V i y l) (mh : V.Map h i j) (ih : V.InjOn h i)
    (mp : V.Map p x y) (rp : View V x i h p) : Meas V.toSets x b y l p := by
  apply basic_meas ay ax.2.1 mp
  rintro d ⟨v,s,fin,_,cy⟩
  obtain ⟨t,pre⟩ := project_event (V := V) mp d
  have hd : Local V i y d := ⟨fun z hz => ((cy z).mp hz).1,v,fin,raw_controls ay.1 fin.1 cy⟩
  exact ⟨t,local_event ax (view_field ax.1 ay.1 mh ih mp rp pre hd),pre⟩

end
end IU11121.ProductSpace
