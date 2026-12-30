import B2PlayPath
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 13000000
open IU16410 IU16410.ZFCModel IU11121.Forcing IU11121.Extension IU13B2.Dyadic.Cross
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {O : IU11121.Forcing.Order V.toSets} {S : Set V.obj}
variable {B x y a b c u v k X Y T f α β γ τ ρ ξ : V.obj}
variable {M : Presentation O} {g : Generic O S}
variable {s t : Nat → V.obj}
open IU16410.ZFCModel.Bank13B2 StemCode Rise
variable {π A U D H L R Q K Z P F N W : V.obj}

variable {i j n d e y₀ y₁ D₀ D₁ J δ : V.obj} {r : Bool}

theorem turnAt.equal (p : playMachine V X a D₀ D₁) (m : V.mem i x ↔ V.mem i y)
    (u : turnAt V D₀ D₁ x i b c) (v : turnAt V D₀ D₁ y i b d) : c = d := by
  rcases u with ⟨l,s⟩|⟨l,s⟩ <;> rcases v with ⟨h,t⟩|⟨h,t⟩
  · exact (map_at p.one s).symm.trans (map_at p.one t)
  · exact (h (m.mp l)).elim
  · exact (l (m.mpr h)).elim
  exact (map_at p.zero s).symm.trans (map_at p.zero t)

theorem gamePath.prefix (p : playMachine V X a D₀ D₁)
    (l : gamePath V X a D₀ D₁ x U) (h : gamePath V X a D₀ D₁ y Y) :
    ∀ n, V.mem n V.omega → MatchesWord V x y n → V.app U n = V.app Y n := by
  have q : ∀ n, V.mem n V.omega → MatchesWord V x y n →
      ∀ b c, V.atPair U n b → V.atPair Y n c → b = c := by
    refine V.induct (push x (push y (push U (V.env Y))))
      (fun s => MatchesWord V (s 1) (s 2) (s 0) →
        ∀ b c, V.atPair (s 3) (s 0) b → V.atPair (s 4) (s 0) c → b = c)
      (by unfold MatchesWord; sets16410) ?_ ?_
    · intro _ b c u v
      exact (map_at l.1 u).symm.trans ((map_at l.1 l.2.1).trans
        ((map_at h.1 h.2.1).symm.trans (map_at h.1 v)))
    intro n i ih e b c u v
    have r := ih (fun j k => e _ ((V.mem_succ _ _).mpr (.inl k))) _ _
      (l.1.2 _ i).2 (h.1.2 _ i).2
    have w := l.2.2 _ i _ b (l.1.2 _ i).2 u
    rw [r] at w
    exact turnAt.equal p (e _ ((V.mem_succ _ _).mpr (.inr rfl))) w
      (h.2.2 _ i _ c (h.1.2 _ i).2 v)
  exact fun n i m => q _ i m _ _ (l.1.2 _ i).2 (h.1.2 _ i).2

def playRead (V : ZFCModel.{0}) (r : Bool) (U B y : V.obj) :=
  ∀ n, V.mem n V.omega → (V.mem n y ↔ ∃ i b, i = seenLength V r n ∧
    V.atPair U i b ∧ V.mem b B)

theorem playRead.bit (l : gamePath V X a D₀ D₁ x U) (h : playRead V r U B y)
    (m : V.mem n V.omega) :
    V.mem n y ↔ V.mem (V.app U (seenLength V r n)) B := by
  refine (h _ m).trans ⟨?_,?_⟩
  · rintro ⟨_,b,rfl,s,t⟩
    exact (map_at l.1 s).symm ▸ t
  have v : V.mem (seenLength V r n) V.omega := by
    cases r
    · exact m
    exact V.laws.infinity.1.2 _ m
  exact fun q => ⟨_,_,rfl,(l.1.2 _ v).2,q⟩

end IU13B2.Dyadic.InternalTree.Loom
