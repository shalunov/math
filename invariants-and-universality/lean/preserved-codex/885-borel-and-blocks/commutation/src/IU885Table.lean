import IU885Series
import IU885Path

/-! One tape holds the prefix tables of every compact piece. A marker
says the represented output bit has been determined. The adjacent bit
then gives its value. -/

namespace InvariantsUniversality.Internal884.Q885
open ZF Column
universe u
variable {M : Type u} [lang.Structure M] [ZF M]
variable {k K i r n w j s m v l z f g x y G L X c b a t : M}
noncomputable section

def Decided (G K i r n : M) :=
  ∀ y z, y ∈ₘ K → z ∈ₘ K → Agree n r y → Agree n r z → (Bit G i y ↔ Bit G i z)
def Positive (G K i r n : M) :=
  ∃ y, y ∈ₘ K ∧ Agree n r y ∧ Bit G i y

def Entry (G L u v z : M) :=
  ∃ k i r n w K, n ∈ₘ ωₘ ∧ Path k i r n w ∧ edge L k K ∧
    ((edge u w z ∧ Decided G K i r n) ∨ (edge v w z ∧ Positive G K i r n))

def Table (G L c : M) := Tape c ∧
  ∀ k i r n K, n ∈ₘ ωₘ → edge L k K → ∀ w : Index M, Path k i r n w.val →
    ((push false w).val ∈ₘ c ↔ Decided G K i r n) ∧
    ((push true w).val ∈ₘ c ↔ Positive G K i r n)

omit [ZF M] in
theorem decided_congr (e : Agree n r s) : Decided G K i r n → Decided G K i s n :=
  fun h y z u v a b => h y z u v (e.trans a) (e.trans b)

omit [ZF M] in
theorem positive_congr (e : Agree n r s) : Positive G K i r n → Positive G K i s n := by
  rintro ⟨y,h,p,t⟩
  exact ⟨y,h,e.symm.trans p,t⟩

set_option maxHeartbeats 4000000 in
theorem table (u : Series G L) : ∃ c, Table G L c := by
  obtain ⟨f,h⟩ := push_rep (M:=M) false
  obtain ⟨g,t⟩ := push_rep (M:=M) true
  obtain ⟨c,e⟩ := separation ωₘ (Entry G L f g) (by iu884_formula)
  refine ⟨c,fun _ p => ((e _).mp p).1,fun k i r n K hn l w a => ?_⟩
  rw [e,e,and_iff_right (push false w).property,and_iff_right (push true w).property]
  constructor
  · refine ⟨?_,fun q => ⟨k,i,r,n,_,K,hn,a,l,.inl ⟨h.2 w,q⟩⟩⟩
    rintro ⟨_,_,_,_,_,_,m,p,j,(⟨d,o⟩|⟨d,_⟩)⟩
    · obtain ⟨_,rfl⟩ := prefix_preimage h d
      obtain ⟨rfl,rfl,rfl,q⟩ := path_inj p a m hn
      obtain rfl := u.1.2.2 _ _ _ j l
      exact decided_congr q o
    · exact Bool.noConfusion (prefix_preimage t d).1
  · refine ⟨?_,fun q => ⟨k,i,r,n,_,K,hn,a,l,.inr ⟨t.2 w,q⟩⟩⟩
    rintro ⟨_,_,_,_,_,_,m,p,j,(⟨d,_⟩|⟨d,o⟩)⟩
    · exact Bool.noConfusion (prefix_preimage h d).1
    · obtain ⟨_,rfl⟩ := prefix_preimage t d
      obtain ⟨rfl,rfl,rfl,q⟩ := path_inj p a m hn
      obtain rfl := u.1.2.2 _ _ _ j l
      exact positive_congr q o

def port (b : Bool) (w : Index M) := push false (push false (push b w))

theorem port_read (j : Interleave c b a) (p : Interleave a r X) (d : Bool) (w : Index M) :
    (port d w).val ∈ₘ X ↔ (push d w).val ∈ₘ c :=
  (read_even p _).trans (read_even j _)

theorem reply_at (q : Readout G g) (h : edge G r t) (o : r ∈ₘ K)
    (d : Decided G K i r n) : Positive G K i r n ↔ i ∈ₘ t := by
  constructor
  · rintro ⟨y,m,u,v⟩
    obtain ⟨_,j,b⟩ := (d y r m o u (fun _ _ => Iff.rfl)).mp v
    exact q.1.2.2 _ _ _ j h ▸ b
  · exact fun v => ⟨r,o,fun _ _ => Iff.rfl,t,h,v⟩

theorem eventually_decided (u : Series G L) (l : edge L k K) (i : M)
    (hi : i ∈ₘ ωₘ) (r : M) : ∃ n, n ∈ₘ ωₘ ∧ Decided G K i r n := by
  obtain ⟨n,p,o⟩ := (u.2 _ _ l).2.1 _ (next_nat hi)
  exact ⟨n,p,fun y z a b h t => o y z a b (h.symm.trans t) i (successor_mem _)⟩

end
end InvariantsUniversality.Internal884.Q885
