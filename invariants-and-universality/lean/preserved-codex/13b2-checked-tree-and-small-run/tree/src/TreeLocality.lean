import TreeReflection
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU16410.CohenRealization
namespace IU13B2.Dyadic.InternalTree
variable {V : ZFCModel.{0}} {X Y U A B C₀ H K T S a b c f g i j k χ x y z : V.obj}
variable {E F R L P N D₀ Q p q r d s t u v w n m l : V.obj}

variable {W : Stock V}

theorem refl (x : V.obj) : V.sub x x := fun _ h => h
theorem down (h : V.sub x y) (k : V.sub y z) : V.sub x z := fun _ a => k _ (h _ a)
theorem small (n : V.mem i V.omega) : V.sub i V.omega := V.omega_ord.1 _ n

theorem left (m : V.mem n V.omega) (t : V.mem i n) : V.sub i n :=
  V.omega_ord.2.1 _ m _ t
theorem join (m : V.mem n V.omega) (l : V.mem i n) : V.sub (V.succ i) n :=
  fun _ h => ((V.mem_succ _ _).mp h).elim (left m l _) (fun e => e.symm ▸ l)
theorem larger (a : V.mem n V.omega) (b : V.mem k V.omega) :
    ∃ d, V.mem d V.omega ∧ V.sub n d ∧ V.sub k d := by
  rcases V.omega_ord.2.2 _ _ a b with e|e|e
  · subst k
    exact ⟨_,a,refl _,refl _⟩
  · exact ⟨_,b,left b e,refl _⟩
  exact ⟨_,a,refl _,left a e⟩

theorem shrink (e : MatchesWord V x y k) (s : V.sub n k) : MatchesWord V x y n :=
  fun _ m => e _ (s _ m)
theorem turn (e : MatchesWord V x y k) : MatchesWord V y x k := fun _ m => (e _ m).symm
theorem chain (e : MatchesWord V x y k) (d : MatchesWord V y z k) : MatchesWord V x z k :=
  fun _ m => (e _ m).trans (d _ m)

def Short (V : ZFCModel.{0}) (t k : V.obj) :=
  ∀ i j x y, Row V t i j x y → V.sub i k ∧ V.sub j k

theorem short_exists (h : V.mem t W.stems) : ∃ n, V.mem n V.omega ∧ Short V t n := by
  obtain ⟨b,g⟩ := (W.stemsets _).mp h
  obtain ⟨B,l⟩ := V.cut V.omega (V.env t)
    (fun e => ∃ i j x y, Row V (e 1) i j x y ∧ (e 0 = i ∨ e 0 = j))
    (by repeat first | apply D.some | apply D.both | apply D.either | apply D.equal | apply dRow)
  change ∀ a, V.mem a B ↔ V.mem a V.omega ∧ ∃ i j x y, Row V t i j x y ∧
    (a = i ∨ a = j) at l
  obtain ⟨R,r⟩ := V.relate t B (V.env t)
    (fun e => ∃ i j x y, e 0 = tag V i j x y ∧ (e 1 = i ∨ e 1 = j))
    (by repeat first | apply dTag | apply D.some | apply D.both | apply D.either | apply D.equal)
  change V.Rel t B R (fun z a => ∃ i j x y, z = tag V i j x y ∧ (a = i ∨ a = j)) at r
  have fin : FiniteSet V B := by
    apply finite_cover (R := R) g
    · intro a ha
      obtain ⟨_,i,j,x,y,m,e⟩ := (l _).mp ha
      exact ⟨_,m,(r.2 _ _ m ha).mpr ⟨i,j,x,y,rfl,e⟩⟩
    intro z m X f
    obtain ⟨i,j,x,y,_,_,_,_,rfl⟩ := (W.table _).mp (b _ m)
    refine finite_sub (B := V.adjoin (V.adjoin V.empty i) j) ?_ (finite_add (finite_add (empty_finite _)))
    intro a ha
    obtain ⟨u,v⟩ := (f _).mp ha
    obtain ⟨i',j',x',y',p,e⟩ := (r.2 _ _ m u).mp v
    obtain ⟨rfl,rfl,_,_⟩ := tag_injective p
    exact (V.adjoin_iff _ _ _).mpr (e.imp (fun w => (V.adjoin_iff _ _ _).mpr (.inr w)) id)
  obtain ⟨n,c,d⟩ := finite_max fin (fun _ u => ((l _).mp u).1)
  refine ⟨_,c,?_⟩
  intro i j x y m
  obtain ⟨i',j',x',y',hi,hj,_,_,p⟩ := (W.table _).mp (b _ m)
  obtain ⟨rfl,rfl,_,_⟩ := tag_injective p
  exact ⟨left c (d _ ((l _).mpr ⟨hi,_,_,_,_,m,.inl rfl⟩)),
    left c (d _ ((l _).mpr ⟨hj,_,_,_,_,m,.inr rfl⟩))⟩

end IU13B2.Dyadic.InternalTree
