import SmallPower1794

/-! The complete internal decoder space, with real-valued outputs, is covered by the old power ordinal. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1794.Extension.Internal.Ordinary.Total
open Cardinal EastonBV EastonBV.Name
universe u
variable {V C R g a b x y z : Obj.{u}}

variable {K M Q J D E F H S T W Y Z i j p q r s t f h : Obj.{u}}

variable {P B : Type (u+1)} [PartialOrder P] [CompleteBooleanAlgebra B]
  {e : Presentation P B} {k : P → Obj.{u}}
variable {O A L U : Obj.{u}}

theorem FlatGraph.unique (tr : Trans U) (hs : S ∈ U) (sub : FullSubsets U O S)
    (f : SetFunction A S F) (h : SetFunction A S H)
    (m : FlatGraph A O S W F) (n : FlatGraph A O S W H) : F.Equiv H := by
  apply fn_ext f h
  intro x hx y hy e'
  obtain ⟨_,hz,t⟩ := (h.2 _ hx).1
  have eq := PSet.Mem.ext fun i => by
    constructor
    · intro a
      have io := PSet.subset_iff.mp ((sub _ (tr hs hz)).mp hz) a
      exact (m _ hx _ hy e' _ io).mp ((n _ hx _ hz t _ io).mpr a)
    · intro a
      have io := PSet.subset_iff.mp ((sub _ (tr hs hy)).mp hy) a
      exact (n _ hx _ hz t _ io).mp ((m _ hx _ hy e' _ io).mpr a)
  exact (PSet.Mem.congr_left (pairSet_congr (.refl _) eq)).mp t

theorem Producer.table_upper (p : Producer V C R g e k)
    (s : SingularData V K M) (q : GroundPower V K Q) (hc : SetAtMost V C K)
    (ha : A ∈ V) (le : SetAtMost V A K) (ho : O ∈ K)
    (hs : S ∈ byNames V C g) (sub : FullSubsets (byNames V C g) O S)
    (hl : L ∈ byNames V C g) (rules : FullFunctions (byNames V C g) A S L) :
    SetAtMost (byNames V C g) L Q := by
  have d := p.context.d
  have hk := s.ground
  have ov := d.trans hk ho
  have old := PSet.subset_iff.mp p.old
  obtain ⟨_,ht,cart⟩ := d.product ha ov
  have ok := d.inclusion ov hk (PSet.subset_iff.mpr fun _ h => s.ordinal.trans ho h)
  have tk := d.square_le hk (s.square d) ha ov le ok ht cart
  obtain ⟨Z,hz,u⟩ := p.powers _ (old ht)
  refine p.context.compose hl hz (old q.ground) ?_ (p.subset_upper s q hc ht tk hz u)
  obtain ⟨_,hb,m⟩ := p.products _ hz _ hl
  obtain ⟨F,hf,r⟩ := p.context.select hb (old ha) (old ov) hs hl _ (fun B => B.flatTest)
  have read (W) (D) (h : pairSet W D ∈ F) : FlatGraph A O S W D := by
    obtain ⟨_,_,w,_,a,_,eq,fg⟩ := ((r _).mp h).2
    obtain ⟨ew,ed⟩ := groundPair_inj eq
    change FlatGraph A O S w a at fg
    simpa only [FlatGraph,PSet.Mem.congr_right ew,PSet.Mem.congr_right ed] using fg
  refine ⟨_,hf,?_,?_⟩
  · intro W _ y hy z hz a b
    exact FlatGraph.unique p.transitive hs sub ((rules _ (p.transitive hl hy)).mp hy)
      ((rules _ (p.transitive hl hz)).mp hz) (read _ _ a) (read _ _ b)
  · intro D hd
    have dv := p.transitive hl hd
    obtain ⟨W,hw,t,fg⟩ := p.flatten (old ha) (old ov) hs dv ((rules _ dv).mp hd) (old ht) cart
    have wz := (u _ hw).mpr t
    obtain ⟨_,h,h₁,h₂⟩ := both W D
    exact ⟨_,wz,(r _).mpr ⟨(m _).mpr ⟨_,wz,_,hd,.refl _⟩,_,h,_,h₁,_,h₂,.refl _,fg⟩⟩

theorem Producer.decoder_bound {I : Type (u+1)} [Finite I]
    {X Y : Obj.{u}} {t : Spaces.{u}} (p : Producer V C R g e k)
    (s : SingularData V K M) (q : GroundPower V K Q) (hc : SetAtMost V C K)
    (ho : omegaCode ∈ K) (hi : keys I ∈ V)
    (f : FullSpaces (byNames V C g) omegaCode K (keys I) X Y t) :
    t.args ∈ V ∧ (∀ x, x ∈ t.args ↔ SetFunction (keys I) K x) ∧
      SetAtMost V t.args K ∧ SetAtMost (byNames V C g) t.rules Q := by
  have d := p.context.d
  obtain ⟨ha,m⟩ := d.finite_space hi s.ground (keys_enum _) p.old p.transitive f.args f.arguments
  have b := d.tuple_bound s q ho hi (keys_enum _) ha m
  exact ⟨ha,m,b,p.table_upper s q hc ha b ho f.reals f.subsets f.rules f.decoderSet⟩

end IU1794.Extension.Internal.Ordinary.Total
end
