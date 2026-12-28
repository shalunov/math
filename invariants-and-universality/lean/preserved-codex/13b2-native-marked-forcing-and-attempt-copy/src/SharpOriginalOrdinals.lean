import SharpGroundRankCoverage
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 13000000
open IU16410 IU16410.ZFCModel IU16410.CohenRealization
open IU11121.Forcing IU11121.Extension
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {O : IU11121.Forcing.Order V.toSets}
variable {S : Set V.obj}

theorem sharp_least_rank_decreases {x y a b : V.obj}
    (hx : sharpLeastCumulative V x a) (hy : sharpLeastCumulative V y b)
    (h : V.mem y x) : V.mem b a := by
  obtain ⟨X,⟨F,hF,edge⟩,xX⟩ := hx.2.1
  have term := hF
  obtain ⟨_,_,rfl,m,r⟩ := term
  have ra := r _ _ edge
  by_cases succ : ∃ i, V.mem i a ∧ a = V.succ i
  · obtain ⟨i,hi,eq⟩ := succ
    have iD := (V.mem_succ _ _).mpr (.inl hi)
    have ed := (m.2 i iD).2
    have hP := ra.1 _ _ hi eq ed
    change X = V.power (V.app F i) at hP
    have sub := (V.laws.power_spec _ _).mp (hP ▸ xX)
    have iOrd := ord_mem hx.1 hi
    obtain ⟨K,Kh⟩ := sharp_ground_cumulative_exists iOrd
    have copy := Kh
    obtain ⟨_,_,rfl,km,_⟩ := copy
    have agree := relative_history_coherent iOrd hx.1
      (fun _ _ _ e g => e.trans g.symm) Kh hF _ ((V.mem_succ _ _).mpr (.inr rfl)) iD
    have member : sharpCumulativeMember V y i :=
      ⟨_,⟨K,Kh,(km.2 _ ((V.mem_succ _ _).mpr (.inr rfl))).2⟩,agree.symm ▸ sub _ h⟩
    rcases sharp_ordinal_trichotomy hy.1 iOrd with e|lt|gt
    · exact e.symm ▸ hi
    · exact hx.1.1 _ hi _ lt
    · exact (hy.2.2 _ gt member).elim
  · obtain ⟨i,Xi,hi,edi,xx⟩ := (ra.2 succ x).mp xX
    have iOrd := ord_mem hx.1 hi
    obtain ⟨K,Kh⟩ := sharp_ground_cumulative_exists iOrd
    have copy := Kh
    obtain ⟨_,_,rfl,km,_⟩ := copy
    have agree := relative_history_coherent iOrd hx.1
      (fun _ _ _ e g => e.trans g.symm) Kh hF _
        ((V.mem_succ _ _).mpr (.inr rfl)) ((V.mem_succ _ _).mpr (.inl hi))
    have eq := agree.trans (map_at m edi)
    have earlier : sharpCumulativeMember V x i :=
      ⟨_,⟨K,Kh,(km.2 _ ((V.mem_succ _ _).mpr (.inr rfl))).2⟩,eq.symm ▸ xx⟩
    exact (hx.2.2 _ hi earlier).elim

/-- Every actual set bank in the original model has one internal rank
map into an actual ordinal that strictly decreases on membership. -/
theorem sharp_ground_rank_bank (V : ZFCModel.{0}) (T : V.obj) :
    ∃ k r, V.Ordinal k ∧ V.Map r T k ∧
      ∀ x y, V.mem y T → V.mem x T → V.mem x y → V.mem (V.app r x) (V.app r y) := by
  obtain ⟨φ,sem⟩ := sharp_least_cumulative_def V 1 0
  have ss (i a : V.obj) : φ.holds V.mem (push a (push i (V.env T))) ↔ sharpLeastCumulative V i a :=
    sem (push a (push i (V.env T)))
  obtain ⟨A,aa⟩ := V.laws.replacement φ (V.env T) T (fun u hu => by
    obtain ⟨a,ha⟩ := sharp_ground_cumulative_covers V u
    exact ⟨a,(ss _ _).mpr ha,fun w hw => sharp_least_cumulative_unique ((ss _ _).mp hw) ha⟩)
  have actual (a : V.obj) : V.mem a A ↔ ∃ u, V.mem u T ∧ sharpLeastCumulative V u a :=
    (aa a).trans (exists_congr fun u => and_congr_right fun _ => ss u a)
  let sup := V.sUnion A
  let b := V.succ sup
  have supOrd : V.Ordinal sup :=
    sharp_union_ordinals (fun a ha => by obtain ⟨_,_,t⟩ := (actual a).mp ha; exact t.1)
  have ob : V.Ordinal b := sharp_succ_ordinal supOrd
  have below (i : V.obj) (hi : V.mem i A) : V.mem i b := by
    obtain ⟨_,_,t⟩ := (actual i).mp hi
    rcases sharp_ordinal_trichotomy t.1 supOrd with e|e|e
    · exact (V.mem_succ _ _).mpr (.inr e)
    · exact (V.mem_succ _ _).mpr (.inl e)
    · exact (not_self ((V.laws.union_spec A sup).mpr ⟨i,hi,e⟩)).elim
  obtain ⟨r,rr⟩ := V.relate T b (V.env T) (fun s => sharpLeastCumulative V (s 0) (s 1))
    (sharp_least_cumulative_def V 0 1)
  change V.Rel T b r (sharpLeastCumulative V) at rr
  obtain ⟨mr,read⟩ := rr.map (fun u hu => by
    obtain ⟨a,ha⟩ := sharp_ground_cumulative_covers V u
    exact ⟨a,below _ ((actual a).mpr ⟨u,hu,ha⟩),ha,fun z _ hz => sharp_least_cumulative_unique hz ha⟩)
  exact ⟨b,r,ob,mr,fun x y hy hx h =>
    sharp_least_rank_decreases (read y hy) (read x hx) h⟩

/-- No new ordinal in the actual original set-forcing model. For every
ordinal name, take its transitive set of ground names and actual
membership-rank graph; the verified forcing rank bound gives an old
ordinal or a member of one. -/
theorem sharp_original_no_new_ordinals (M : Presentation O) (g : Generic O S)
    (x : (extension M g).obj) (ox : (extension M g).Ordinal x) :
    ∃ a, V.Ordinal a ∧ check M g a = x := by
  let E := extension M g
  let j := check M g
  obtain ⟨τ,e⟩ := Quotient.exists_rep x
  change g.name τ = x at e
  subst x
  obtain ⟨T,tr,τT⟩ := ground_transitive_cover V τ
  obtain ⟨k,r,ok,rmap,down⟩ := sharp_ground_rank_bank V T
  let a := V.app r τ
  have oa := ord_mem ok (rmap.2 _ τT).1
  have up := sharp_checked_ordinal M g oa
  have bd := sharp_original_ordinal_name_bound M g tr τT ok rmap
    (fun b c hc hb => down _ _ hc (tr _ hc _ hb) hb) ox
  rcases ord_compare ox up with sub|h
  · exact ⟨a,oa,E.laws.ext _ _ fun i => ⟨sub i,bd i⟩⟩
  · obtain ⟨b,hb,e⟩ := ((extension_spec M g).1 _ _).mp h
    exact ⟨b,ord_mem oa hb,e⟩

end IU13B2.Dyadic.InternalTree.Loom
