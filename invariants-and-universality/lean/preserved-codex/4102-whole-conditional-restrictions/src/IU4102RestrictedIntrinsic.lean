import IU4102RestrictedRead

open IU16410 IU823FO IU4101ADRecoding IU4101ChartLift IU4101PhysicalTopology
open IU4101RawPayload IU4101ActualRankQueries IU4101OrdinalAlphabet
open IU4101Fusion IU4101Chart IU4101Lock IU4102.Native
open IU4101PhysicalEdgeRows IU4101LimitLocation IU4101PhysicalRecordRestriction
open IU4101PhysicalPacketRoster IU4101PhysicalLookupJoin IU4101RenderedRestrictionWords
noncomputable section
namespace IU4102PreparedSplit
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
attribute [local instance] IU4101Fusion.instMem
set_option maxHeartbeats 32000000
set_option maxRecDepth 15000

variable (s : Setting M) (h : Batch M)
variable {D₀ H d t x k i c c' p p' q q' : M.obj} {m n l r U V' : N M}

open IU4101OrderedNumericWords IU4101NumericBorel IU4101RecordKeyFilter IU4101RestrictionSemanticCongruence
open IU4101PhysicalKeyBorel IU4101SuccessorRecords IU4101RenderVectors Classical
open IU4101UpperRenderedWord IU4101ActualSuccessorNOR IU4101PhysicalLabelWord
open IU4101SuccessorAlphabet IU4101MarkerSpine IU4101DepthSort
variable {a b u z j : N M}

theorem keys_word (H d : M.obj) (u a : N M) :
    ∃ U, Within s H d u U ∧ KeysSeen s H d u a U := by
  let w := keptAt s H d u a
  let f (j : N M) := lo (oldTriple a (look w j))
  have inside : Inside f := graph_exists
    ((Num.const (triples a)).look ((Num.const w).look (Num.norm (V.root M)))).lo
  have all := member_positions (kept_by_code s H d u a) (lo (triples a))
  refine ⟨tab (lo w) f,?_,?_⟩
  · intro j hj
    rw [lo_tab] at hj
    rw [look_tab inside hj]
    exact ((all _).mp ⟨j,hj,rfl⟩).2
  intro j hj hit
  obtain ⟨l,lt,eq⟩ := (all j).mpr ⟨hj,hit⟩
  refine ⟨l,by rw [lo_tab]; exact lt,?_⟩
  change l < lo w at lt
  rw [look_tab inside lt]
  unfold f w keptAt
  rw [eq]

theorem within_cross (test : Cross s.P s.B s.C s.E d t u U V') (on : Within s H d u U) :
    Within s H t u V' :=
  fun _ hj => (test.2 _ (test.1.symm ▸ hj)) ▸ on _ (test.1.symm ▸ hj)

theorem within_append (ha : Within s H d u a) (hb : Within s H d u b) :
    Within s H d u (append a b) := by
  intro j hj
  rcases (append_members a b _).mp ⟨j,hj,rfl⟩ with ⟨l,lt,e⟩ | ⟨l,lt,e⟩
  · rw [← e]
    exact ha l lt
  rw [← e]
  exact hb l lt

theorem samples_on (sub : M.sub H (alphabet (bookOf s h) d k))
    (sub' : M.sub H (alphabet (bookOf s h) t k)) (a b w : N M) (on : Over s H d k w) :
    let u := rankIndex s.P k
    ∃ U V', Within s H d u U ∧ Cross s.P s.B s.C s.E d t u U V' ∧
      KeysSeen s H d u a U ∧ KeysSeen s H t u b V' ∧
      ∀ x, Occurs s d u w x → Occurs s d u U x := by
  let u := rankIndex s.P k
  obtain ⟨x,hx,kx⟩ := keys_word s H d u a
  obtain ⟨y,hy,ky⟩ := keys_word s H t u b
  obtain ⟨z,yz⟩ := over_copy s h (d:=t) (U:=y) sub hy
  let U := append (append x z) w
  have hu := within_append s (within_append s hx (within_cross s yz hy)) on
  obtain ⟨V',test⟩ := over_copy s h (d:=d) (U:=U) sub' hu
  refine ⟨U,V',hu,test,?_,?_,fun _ hit => occurs_append s hit⟩
  · exact fun _ lt ok => occurs_left s (occurs_left s (kx _ lt ok))
  exact fun _ lt ok => occurs_other (s:=s) test
    (occurs_left s (occurs_append s (occurs_other (s:=s) yz (ky _ lt ok))))

theorem empty_over (H d k : M.obj) : Over s H d k (cp 0 0) := by
  intro j hj
  rw [lo_cp] at hj
  exact (lt0 j hj).elim

theorem restriction_iff_fields (ia : M.mem i s.P.a) (pr : IU4102.succ k i)
    (sub : M.sub H (alphabet (bookOf s h) d k)) (sub' : M.sub H (alphabet (bookOf s h) t k)) :
    Restricted s H d t k i m n ↔ RestrictionMatch s H d t (rankIndex s.P k) (rankIndex s.P i)
      (full s d i m) (full s t i n) := by
  refine ⟨fun eq => ?_,restricted_of_fields s ia pr⟩
  let u := rankIndex s.P k
  let a := full s d i m
  let b := full s t i n
  let R := fun U V' => Within s H d u U ∧ Cross s.P s.B s.C s.E d t u U V' ∧
    KeysSeen s H d u a U ∧ KeysSeen s H t u b V'
  have ka := s.trees.height.1 _ ia _ (IU4103.succMem pr)
  obtain ⟨kEq,au⟩ := rank_index_actual (P:=s.P) ka
  obtain ⟨iEq,az⟩ := rank_index_actual (P:=s.P) ia
  refine read_restriction_match s (R:=R) au az (by rwa [kEq,iEq])
    (full_ranks s ia pr _ _) (full_ranks s ia pr _ _) ?_ (fun _ _ p => p.2.1) ?_
    (fun _ _ p => p.1) (fun _ _ p => p.2.2) (fun _ _ p => eq _ _ p.1 p.2.1)
  · obtain ⟨U,V',on,test,keys,keys',_⟩ := samples_on s h sub sub' a b _ (empty_over s H d k)
    exact ⟨U,V',on,test,keys,keys'⟩
  intro x hx
  obtain ⟨l,rfl⟩ := (alphabet_members _ _ _ _ _ _ _).mp (sub _ hx)
  have ok : Over s H d k (single l) := by
    intro j hj
    rw [single_len] at hj
    rcases ltS.mp hj with rfl | lt
    · rw [single_read]
      exact hx
    exact (lt0 j lt).elim
  obtain ⟨U,V',on,test,keys,keys',hit⟩ := samples_on s h sub sub' a b _ ok
  exact ⟨U,V',⟨on,test,keys,keys'⟩,hit _ (occurs_single s _)⟩

#print axioms samples_on
#print axioms restriction_iff_fields
end IU4102PreparedSplit
