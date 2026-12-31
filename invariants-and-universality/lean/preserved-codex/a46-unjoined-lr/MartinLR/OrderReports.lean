import MartinLR.ThroughSteady
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
open FirstJump.Internal (Above AboveJump Cofinal Shared cone_cofinal)
noncomputable section
namespace MartinLR
open Classical Computes Hyp
universe u
variable {M : Model.{u}} {F : Real M → M.obj}
set_option maxHeartbeats 3000000
set_option maxRecDepth 5500

/-- The code oracle can be hyperarithmetic independently of whether the
stream itself is hyperarithmetic. Insert the first row before instantiating
the scheduler so that the residual array has the fixed order K. -/
theorem reports_of_ranks (ad : AD M) (dc : DC M) (d : DegreeMap F)
    (a : OnCone (Above F)) (p : OnCone (Preserves F))
    (q : Cofinal (RankedAt HypOrder F)) :
    OnCone (Raises F) ∧ ∃ K, Full K ∧ Cofinal (Replay.Reported F K) := by
  obtain ⟨K,k,c⟩ := fixed_weights ad d q
  have g := strict_of_ranks ad d a q
  have rows : Cofinal (RankedAt (RankOrder (onePlus K)) F) := by
    apply often_map (cone_cofinal c)
    rintro x ⟨l,A,r,e,t,m,w⟩
    exact ⟨A,r,e,t,m,Weighted.Ranked.upper w (first_hierarchy k l)⟩
  exact ⟨g,K,k,Space.ordered_reports (v₀:=k) ad dc d g
    (ordered_branch ad dc d a p (first_full k) rows)⟩

/-- Here the comparison is on the input joined with just one relative
random. Preservation in the exclusion theorem still concerns the full output. -/
def JoinedStream (F : Real M → M.obj) (x B : Real M) :=
  ∃ A r, F x = degree A ∧ TLe r A ∧ MartinLof x r ∧ LR (join x r) B

theorem stream_to_ranks (ad : AD M) (d : DegreeMap F)
    (c : Cofinal (fun x => ∃ B, HYP x B ∧ JoinedStream F x B)) :
    Cofinal (RankedAt HypOrder F) := by
  have definable : PairD M (JoinedStream F) := by
    intro Γ C X B x b
    apply D.exR
    apply D.exR
    let a := (RV.view (V.last C)).up
    let r := RV.view (V.last C.up)
    exact ((d.1.graph x.up.up).eq (V.degree a)).and
      ((D.TLe r a).and ((mlD x.up.up r).and (lrD (x.up.up.join r) b.up.up)))
  have inv : ∀ x y, degree x = degree y → ∀ B, JoinedStream F x B → JoinedStream F y B := by
    rintro x y e B ⟨A,r,v,t,m,z⟩
    have l := ((degree_eq x y).mp e).2
    exact ⟨A,r,(d.2.2 x y e).symm.trans v,t,random_down l m,
      z.lower (join_le (l.trans (join_l _ _)) (join_r _ _))⟩
  have w : Hyp.Cof (fun x => ∃ B, JoinedStream F x B ∧ HYP x B) := by
    intro b
    obtain ⟨x,l,B,s,h⟩ := c b
    exact ⟨x,l,B,h,s⟩
  obtain ⟨K,k,u⟩ := Hyp.fixed_cone (P:=JoinedStream F) ad definable inv w
  apply often_map (cone_cofinal u)
  rintro x ⟨l,B,⟨A,r,e,t,m,q⟩,_,j⟩
  exact ⟨A,r,e,t,m,hierarchy K x,⟨K,l,k.1,TLe.refl _⟩,Weighted.ranked_fixed j q⟩

end MartinLR

