import IU885Point
/-! The canonical fair image uses the completion on all quotient events.
The null-exception form of its definition permits separation in the same model. -/
namespace InvariantsUniversality.Internal884.Q885.Split
open ZF InvariantsUniversality.Internal884.Bind Transfer
open IU822Internal.Budget
universe u
variable {M : Type u} [lang.Structure M] [ZF M]
set_option maxRecDepth 10000
set_option maxHeartbeats 6000000


variable {c f μ Q p Y h R A B D T N : M}

def OneOn (μ h B : M) := ∃ N, edge μ N ∅ₘ ∧ ∀ x y, edge h x y → ¬y ∈ₘ B → x ∈ₘ N

def FairImage (Y h μ R : M) := ∀ B, B ∈ₘ R ↔ Sub B Y ∧ OneOn μ h B

theorem fair_image (Y h μ : M) : ∃ R, FairImage Y h μ R := by
  obtain ⟨R,r⟩ := separation (power Y) (OneOn μ h) (by iu884_formula)
  exact ⟨R,fun B => (r _).trans (and_congr_left fun _ => power_spec)⟩

theorem one_iff (s : Scope μ Q p) (j : MapOn h (power ωₘ) Y) (e : Back h B A) :
    OneOn μ h B ↔ Complete μ A (IU851.Join.full (model M)) := by
  have z := IU851.Join.host (model M)
  have l := s.2.2.2.2.2.1.1.1
  have u := s.2.2.2.2.2.1.1.2
  have w := s.2.2.2.1
  have i : Sub A (power ωₘ) := fun _ k => ((e _).mp k).1
  constructor
  · rintro ⟨N,n,k⟩
    obtain ⟨T,d⟩ := z.hasDiff (power ωₘ) N
    have b := (l.1.pair n).1
    have t := IU845.Borel.diff s.1 (bor_full M) b z d
    obtain ⟨x,a⟩ := l.1.get t
    have v : IU845.Diff (power ωₘ) T N := by
      intro y
      rw [d]
      exact ⟨fun h => ⟨b.1 _ h,fun r => r.2 h⟩,fun h => by
        by_contra r
        exact h.2 ⟨h.1,r⟩⟩
    have eq := cut_erase w (IU845.Join.diffSplit l t.1 v u a n)
    subst x
    refine ⟨i,T,power ωₘ,t,bor_full M,?_,i,a,u⟩
    intro x hx
    obtain ⟨m,r⟩ := (d x).mp hx
    obtain ⟨y,a'⟩ := j.2.1 _ m
    exact (pre_iff j e a').mpr (Classical.byContradiction fun no => r (k _ _ a' no))
  rintro ⟨_,T,_,t,_,i',_,a,_⟩
  obtain ⟨N,d⟩ := z.hasDiff (power ωₘ) T
  obtain ⟨x,n⟩ := l.1.get (IU845.Borel.diff s.1 (bor_full M) t z d)
  have r := cut_cancel (l.1.pair a).2 (l.1.pair n).2 (IU845.Join.diffSplit l t.1 d u a n)
  exact ⟨N,z.emptyEq r w ▸ n,fun x y k m => (d _).mpr ⟨(j.val k).1,
    fun l' => m ((pre_iff j e k).mp (i' x l'))⟩⟩

theorem FairImage.read (v : FairImage Y h μ R) (s : Scope μ Q p)
    (j : MapOn h (power ωₘ) Y) (b : Sub B Y) (e : Back h B A) :
    B ∈ₘ R ↔ Complete μ A (IU851.Join.full (model M)) :=
  (v _).trans ((and_iff_right b).trans (one_iff s j e))

theorem FairImage.ultra (v : FairImage Y h μ R) (s : Scope μ Q p)
    (j : MapOn h (power ωₘ) Y) (g : Law c f μ) (ad : AD M)
    (i : ∀ B A, Back h B A → InvariantEvent A) : Ultra Y R := by
  have z := IU851.Join.host (model M)
  have r (B) (l : B ∈ₘ R) := (v B).mp l
  refine ⟨fun _ k => (r _ k).1,(v Y).mpr ⟨sub_self _,_,(IU845.scopeEmptyValue z s).2,
    fun _ _ e a => (a (j.val e).2).elim⟩,?_,?_,?_,?_⟩
  · intro k
    have a : Back h ∅ₘ ∅ₘ := fun x => iff_of_false (s.2.2.2.1 _)
      (fun ⟨_,_,_,m⟩ => s.2.2.2.1 _ m)
    obtain ⟨b,e⟩ := IU845.scopeEmptyValue z s
    have l := (v.read s j (r _ k).1 a).mp k
    exact s.distinct z (complete_unique (g.fair ad).1.1 l
      ⟨b.1,_,_,b,b,sub_self _,sub_self _,e,e⟩)
  · intro B D k m u
    obtain ⟨_,N,n,l⟩ := r _ k
    exact (v _).mpr ⟨u,N,n,fun _ y e a => l _ _ e (fun t => a (m y t))⟩
  · intro B D k m
    obtain ⟨b,N,n,l⟩ := r _ k
    obtain ⟨_,T,t,y⟩ := r _ m
    obtain ⟨U,u,w⟩ := IU845.null_union_pair z s n t
    refine (v _).mpr ⟨fun _ a => b _ ((mem_cap _ _ _).mp a).1,U,u,fun x q e a => (w _).mpr ?_⟩
    by_cases hq : q ∈ₘ B
    · exact .inr (y _ _ e (fun o => a ((mem_cap _ _ _).mpr ⟨hq,o⟩)))
    exact .inl (l _ _ e hq)
  intro B D b d
  obtain ⟨A,e⟩ := back h B
  rcases invariant_dichotomy g ad s (i _ _ e) with k|⟨_,_,T,_,_,_,a,_,t⟩
  · exact .inl ((v.read s j b e).mpr k)
  refine .inr ((v _).mpr ⟨fun _ k => ((d _).mp k).1,T,t,fun x y l m => a x ?_⟩)
  exact (pre_iff j e l).mpr (Classical.byContradiction fun n => m ((d _).mpr ⟨(j.val l).2,n⟩))
