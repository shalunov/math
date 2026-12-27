import K852Numbers
open IU16410 IU823FO IU821FO Classical
noncomputable section
namespace IU852FO
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 1400000
set_option maxRecDepth 3500
variable {Γ : Type u} {A : Ctx M Γ}
variable {x y : Γ → Real M} {i j : Γ → N M}
open IU851 (times UnitValue Adds)
local infixl:70 " ⊗ " => prod
local infixl:65 " ⊞ " => plus

open IU851 (Below)
variable {X Y Z : M.obj} {a b k l r : N M}

/-- Upper bounds in the precise rational coding of IU851. -/
def Upper (M : Model.{u}) (X : M.obj) (k r : N M) :=
  ∀ a b : N M, b ≠ 0 → IU851.Below M X a b → prod a r < prod k b
theorem upperD {f : Γ → M.obj} (u : V A f) (p : Num A i) (q : Num A j) :
    D A (fun t => Upper M (f t) (i t) (j t)) := by
  unfold Upper IU851.Below Sets.atPair prod times; fx

theorem below_lt (v : UnitValue M X) (p : IU851.Below M X a b) : a < b := by
  rcases p with ⟨_,h⟩|⟨ne,t⟩
  · exact h
  rcases v with rfl|e|w
  · exact (M.empty_spec _ t).elim
  · exact (ne e).elim
  obtain ⟨m,n,d,h⟩ := w.1 _ t
  obtain ⟨c,g⟩ := op_inj (M:=M) d
  rwa [N.ext c,N.ext g]

theorem rise (v : UnitValue M X) (p : IU851.Below M X a b) :
    ∃ c d : N M, IU851.Below M X c d ∧ a ⊗ d < c ⊗ b := by
  rcases v with rfl|rfl|w
  · exact (IU851.lower_zero _ _ p).elim
  · have h := below_lt (X:=M.one) (.inr (.inl rfl)) p
    refine ⟨S a,S b,.inl ⟨rfl,ss.mpr h⟩,?_⟩
    rw [mulS,Smul]; exact strictR _ h
  exact w.2.2.1 _ _ p

theorem below_pos (v : UnitValue M X) (n : X ≠ M.empty) :
    ∃ a b : N M, IU851.Below M X a b ∧ 0 < a := by
  obtain ⟨_,_,_,w⟩ := IU851.positive_lower v n
  obtain ⟨c,d,t,s⟩ := rise v w
  refine ⟨c,d,t,nzPos ?_⟩
  intro e; rw [e,zmul] at s; exact lt0 _ s

theorem below_mono (v : UnitValue M X) (w : UnitValue M Y)
    (p : Adds M X Y Z) (h : IU851.Below M X a b) : IU851.Below M Z a b := by
  rcases p with ⟨rfl,_⟩|⟨_,rfl⟩|⟨_,ny,t⟩
  · exact (IU851.lower_zero _ _ h).elim
  · exact h
  obtain ⟨i,j,u,l⟩ := rise v h
  obtain ⟨c,d,nd,y⟩ := IU851.positive_lower w ny
  have pos : 0 < b := llt (zle _) (below_lt v h)
  have pj : 0 < j := llt (zle _) (below_lt v u)
  refine (t a b (Ne.symm (ne_of_lt pos))).mpr
    ⟨i,j,c,d,Ne.symm (ne_of_lt pj),nd,u,y,?_⟩
  change a ⊗ (j ⊗ d) < b ⊗ (i ⊗ d ⊞ c ⊗ j)
  rw [mulP,←mulA,←mulA b i,mulC b i]
  exact tll (mulLt l (nzPos nd)) (leP _ _)

theorem upper_sub (u : Upper M Z k r) (v : UnitValue M X) (w : UnitValue M Y)
    (p : Adds M X Y Z) : Upper M X k r :=
  fun _ _ nb h => u _ _ nb (below_mono v w p h)

theorem upper_half (u : Upper M Z 1 r) (v : UnitValue M X)
    (p : Adds M X X Z) : Upper M X 1 (r ⊞ r) := by
  intro a b nb h
  rcases p with ⟨rfl,_⟩|⟨rfl,_⟩|⟨_,_,t⟩
  · exact (IU851.lower_zero _ _ h).elim
  · exact (IU851.lower_zero _ _ h).elim
  obtain ⟨i,j,x,l⟩ := rise v h
  have pj : 0 < j := llt (zle _) (below_lt v x)
  have nj := Ne.symm (ne_of_lt pj)
  rw [mulP,←Pmul]
  apply u _ _ nb
  refine (t _ _ nb).mpr ⟨i,j,i,j,nj,nj,x,x,?_⟩
  change (a ⊞ a) ⊗ (j ⊗ j) < b ⊗ (i ⊗ j ⊞ i ⊗ j)
  rw [Pmul,mulP,←mulA,←mulA b i,mulC b i]
  exact sumLt (mulLt l pj) (mulLt l pj)

theorem upper_add (p : Adds M X Y Z) (pr : 0 < r)
    (x : Upper M X k r) (y : Upper M Y l r) : Upper M Z (k ⊞ l) r := by
  intro n d nd h
  rcases p with ⟨_,rfl⟩|⟨_,rfl⟩|⟨_,_,t⟩
  · exact tll (y _ _ nd h) (mulLe (leQ _ _) d)
  · exact tll (x _ _ nd h) (mulLe (leP _ _) d)
  obtain ⟨a,b,c,e,nb,ne,u,v,s⟩ := (t n d nd).mp h
  change n ⊗ (b ⊗ e) < d ⊗ (a ⊗ e ⊞ c ⊗ b) at s
  have w := mulLt s pr
  rw [mulSwap, mulA d, mulC d] at w
  have q := sumLt (mulLt (x a b nb u) (nzPos ne)) (mulLt (y c e ne v) (nzPos nb))
  rw [mulSwap a,mulSwap c,←Pmul,mulA k,mulA l,mulC e b,←Pmul] at q
  have z := trans w (mulLt q (nzPos nd))
  rw [mulSwap (k ⊞ l)] at z
  exact mulDrop z
end IU852FO
