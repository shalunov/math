import IU11121Cofinal
set_option maxHeartbeats 6500000
set_option maxRecDepth 2500
open IU16410 IU16410.ZFCModel
namespace IU11121.ProductSpace
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n : V.obj}
noncomputable section
variable {A B C : N V}

theorem union_maps (cl : FieldOf V j x c) (m : V.Map p V.omega c) (k : V.Map q V.omega c)
    (hp : Inc V.toSets p) (hq : Inc V.toSets q) :
    ∃ g, V.Map g V.omega c ∧ Inc V.toSets g ∧
      ∀ n, V.mem n V.omega → UnionOf V.toSets (V.app p n) (V.app q n) (V.app g n) := by
  obtain ⟨r,hr⟩ := V.relate V.omega c (push p (V.env q))
    (fun z => ∃ a b, V.atPair (z 2) (z 0) a ∧ V.atPair (z 3) (z 0) b ∧ UnionOf V.toSets a b (z 1))
    (by unfold UnionOf; int16410)
  obtain ⟨g,mg,sel⟩ := select hr (by
    intro n hn
    obtain ⟨t,h⟩ := union_set V (V.app p n) (V.app q n)
    exact ⟨t,(cl _).mpr (local_cup ((cl _).mp (m.2 _ hn).1) ((cl _).mp (k.2 _ hn).1) h),_,_,
      (m.2 _ hn).2,(k.2 _ hn).2,h⟩)
  have read (n) (hn : V.mem n V.omega) :
      UnionOf V.toSets (V.app p n) (V.app q n) (V.app g n) := by
    obtain ⟨u,v,e,f,h⟩ := sel _ hn
    change V.atPair p n u at e
    change V.atPair q n v at f
    rw [map_at m e,map_at k f]
    exact h
  refine ⟨g,mg,?_,read⟩
  intro n hn r h
  exact (read _ (V.laws.infinity.1.2 _ hn) _).mpr
    (((read _ hn _).mp h).imp (hp _ hn r) (hq _ hn r))

theorem union_maps_un (a1 : UnionSeq V.toSets p a) (a2 : UnionSeq V.toSets q d)
    (un : UnionOf V.toSets a d t)
    (read : ∀ n, V.mem n V.omega → UnionOf V.toSets (V.app p n) (V.app q n) (V.app g n)) :
    UnionSeq V.toSets g t := by
  intro r
  rw [un,a1,a2]
  constructor
  · rintro (⟨n,hn,h⟩|⟨n,hn,h⟩)
    · exact ⟨n,hn,(read _ hn _).mpr (.inl h)⟩
    · exact ⟨n,hn,(read _ hn _).mpr (.inr h)⟩
  · rintro ⟨n,hn,h⟩
    exact ((read _ hn _).mp h).elim (fun l => .inl ⟨n,hn,l⟩) (fun l => .inr ⟨n,hn,l⟩)

theorem opens_add (sp : Space V j x) (l : Ledger V j x c f)
    (oa : Opens V c a) (od : Opens V c d) (dis : Disjoint V.toSets a d)
    (un : UnionOf V.toSets a d t) (ha : Outer V c f a u)
    (hd : Outer V c f d v) (ht : Outer V c f t w) : Add V.toSets u v w := by
  obtain ⟨p,mp,ip,up⟩ := oa
  obtain ⟨q,mq,iq,uq⟩ := od
  obtain ⟨g,mg,ig,read⟩ := union_maps l.1 mp mq ip iq
  refine limit_add (field_limit sp l ha mp ip up) (field_limit sp l hd mq iq uq)
    (field_limit sp l ht mg ig (union_maps_un (V := V) up uq un read)) ?_
  intro n
  exact score_add sp l (mp.2 _ n.num).1 (mq.2 _ n.num).1 (fun z h k =>
    dis z ((up _).mpr ⟨_,n.num,h⟩) ((uq _).mpr ⟨_,n.num,k⟩)) (read _ n.num)

theorem opens_union (cl : FieldOf V j x c) (oa : Opens V c a) (od : Opens V c d)
    (un : UnionOf V.toSets a d t) : Opens V c t := by
  obtain ⟨p,mp,ip,up⟩ := oa
  obtain ⟨q,mq,iq,uq⟩ := od
  obtain ⟨g,mg,ig,read⟩ := union_maps cl mp mq ip iq
  exact ⟨g,mg,ig,union_maps_un (V := V) up uq un read⟩

end
end IU11121.ProductSpace

