import IU13BODescent

/-! Strict extension on the actual tree, including the empty root. The
finite graphs are compared by inclusion, using the original header. -/
noncomputable section
namespace IU13B.Outer
open IUActualGroundForcing IU13B.First.Ground IU13B.Arith IU13B.Tables IU13B.Internal IU13B.Factor IU13B.Search ZFSet
open scoped Classical
variable {M : Z} {P : InternalForcing M} {g : Ground}
variable {a : Assignment} {e : Search.Enum} {v : ℕ → Second} {T Y : Z} {k : ℕ} {s : Stem}

def Longer (x y : Z) :=
  ∃ h m u, y = pair h (pair m u) ∧
    (x = ∅ ∨ ∃ n t, x = pair h (pair n t) ∧ n ∈ m ∧ t ⊆ u)

def Edges (T R : Z) :=
  ∀ x y, pair x y ∈ R ↔ x ∈ T ∧ y ∈ T ∧ Longer x y

def Grow (M x y : Z) :=
  ∃ h ∈ M, ∃ m ∈ M, ∃ u ∈ M, y = pair h (pair m u) ∧
    (x = digit 0 ∨ ∃ n ∈ M, ∃ t ∈ M, x = pair h (pair n t) ∧ n ∈ m ∧ Sub t u)

theorem grow_iff (P : InternalForcing M) {x y : Z} (mx : x ∈ M) (my : y ∈ M) :
    Grow M x y ↔ Longer x y := by
  constructor
  · rintro ⟨h,_,m,_,u,_,rfl,a⟩
    refine ⟨h,m,u,rfl,?_⟩
    rcases a with e | ⟨n,_,t,_,l,k,s⟩
    · exact .inl (by simpa [digit] using e)
    · exact .inr ⟨n,t,l,k,sub_iff.mp s⟩
  · rintro ⟨h,m,u,rfl,a⟩
    obtain ⟨mh,r⟩ := parts P my
    obtain ⟨mm,mu⟩ := parts P r
    refine ⟨h,mh,m,mm,u,mu,rfl,?_⟩
    rcases a with e | ⟨n,t,rfl,k,l⟩
    · exact .inl (by simpa [digit] using e)
    · obtain ⟨mn,mt⟩ := parts P (parts P mx).2
      exact .inr ⟨n,mn,t,mt,rfl,k,sub_iff.mpr l⟩

namespace Syntax
open IUActualGroundForcing.Membership
local notation "op" => IUActualGroundForcing.Membership.pack
local notation "exm" => IUActualGroundForcing.Membership.E
local notation "allm" => IUActualGroundForcing.Membership.A
def grow (zero x y : Tm) := exm fun h => exm fun m => exm fun u =>
  both (equal y (op h (op m u))) (either (equal x zero) (exm fun n => exm fun t =>
    both (equal x (op h (op n t))) (both (member n m) (Search.Expr.sub t u))))

def edges : Formula :=
  (fun (T z p : Tm) => Eb T fun x => Eb T fun y => both (equal p (op x y)) (grow z x y))
    (bound 0) (bound 1) (bound 2) 3

theorem edges_ok : edges.Scoped 3 := by decide
end Syntax

theorem edges_mem (sep : Separates g.M) (mt : T ∈ g.M) :
    ∃ R ∈ g.M, Edges T R := by
  have cv : Params g.M [digit 0,T] := cons (cons (by simp [Params]) mt) (g.nat _)
  have box := (g.B.checkFragment g.P).prod mt mt
  have cut' : DecisionFormula.Separate g.M (prod T T)
      (fun p => ∃ x ∈ T, ∃ y ∈ T, p = pair x y ∧ Grow g.M x y) :=
    cut g.P g.B sep _ cv _ Syntax.edges_ok box
  obtain ⟨R,mr,r⟩ := cut'
  refine ⟨R,mr,fun x y => ?_⟩
  constructor
  · intro h
    obtain ⟨u,m,v,n,e,t⟩ := ((r _ (g.P.down mr h)).mp h).2
    obtain ⟨rfl,rfl⟩ := pair_inj.mp e
    exact ⟨m,n,(grow_iff g.P (g.P.down mt m) (g.P.down mt n)).mp t⟩
  · rintro ⟨m,n,t⟩
    have h := pair_mem_prod.mpr ⟨m,n⟩
    exact (r _ (g.P.down box h)).mpr ⟨h,x,m,y,n,rfl,
      (grow_iff g.P (g.P.down mt m) (g.P.down mt n)).mpr t⟩

def word (h : Z) (n : ℕ) (w : Fin n → Z) := pair h (pair (digit n) (tab n w))

theorem longer_iff {h b : Z} {m n : ℕ} {w : Fin n → Z} {u : Fin m → Z} :
    Longer (word h n w) (word b m u) ↔ h = b ∧ n < m ∧ tab n w ⊆ tab m u := by
  constructor
  · rintro ⟨j,l,v,p,q⟩
    obtain ⟨rfl,r⟩ := pair_inj.mp p
    obtain ⟨rfl,rfl⟩ := pair_inj.mp r
    rcases q with e | ⟨d,t,e,k,f⟩
    · exact (pair_ne _ _ e).elim
    obtain ⟨a,p⟩ := pair_inj.mp e
    obtain ⟨rfl,rfl⟩ := pair_inj.mp p
    exact ⟨a,inside.mp k,f⟩
  · rintro ⟨rfl,l,t⟩
    exact ⟨_,_,_,rfl,.inr ⟨_,_,rfl,inside.mpr l,t⟩⟩

theorem path_chain {R : Z} (edge : Edges T R) (tr : Tree a e v T)
    {u : ℕ → Z} (h : Path T u) : ∃ c, Chain T R c := by
  obtain ⟨s,k,_,b⟩ := (path_iff tr _).mp h
  let w (n) (j : Fin n) := u (j.val+1)
  refine ⟨fun n => word (tag s k) n (w n),b,fun i =>
    (edge _ _).mpr ⟨b i,b (i+1),longer_iff.mpr ⟨rfl,Nat.lt_succ_self _,?_⟩⟩⟩
  intro z l
  obtain ⟨j,rfl⟩ := mem_range.mp l
  exact mem_range.mpr ⟨Fin.castSucc j,rfl⟩

end IU13B.Outer
