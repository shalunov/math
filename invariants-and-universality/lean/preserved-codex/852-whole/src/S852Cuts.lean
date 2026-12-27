import K852Final
open IU16410 IU823FO IU821FO IU852FO Classical
open IU851 (UnitValue Adds BorelProb Fair C mem_cup mem_compl mem_meet mem_pre)
noncomputable section
namespace IU852FO.Sampler
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 1800000
set_option maxRecDepth 3900
variable {Γ : Type u} {A : Ctx M Γ}
variable {x y : Γ → Real M} {i j : Γ → N M} {f g : Γ → M.obj}
local infixl:70 " ⊗ " => prod
local infixl:65 " ⊞ " => plus
variable {X Y Z T μ coin : M.obj} {a b c d e n m k : N M}

theorem blD (v : V A f) (u : Num A i) (w : Num A j) :
    D A (fun s => IU851.Below M (f s) (i s) (j s)) := by
  unfold IU851.Below Sets.atPair; fd

theorem down (v : UnitValue M X) (p : IU851.Below M X c d) (b0 : b ≠ 0)
    (h : a ⊗ d < c ⊗ b) : IU851.Below M X a b := by
  have l := below_lt v p
  rcases v with rfl|rfl|w
  · exact (IU851.lower_zero _ _ p).elim
  · refine .inl ⟨rfl,mulDrop (tll h ?_)⟩
    rw [mulC b d]; exact mulLe (le_of_lt l) _
  exact w.2.1 _ _ _ _ b0 (Ne.symm (ne_of_lt (llt (zle _) l))) h p

theorem weak (v : UnitValue M X) (p : IU851.Below M X c d) (b0 : b ≠ 0)
    (h : a ⊗ d ≤ c ⊗ b) : IU851.Below M X a b := by
  obtain ⟨i,j,z,r⟩ := rise v p
  have l := mulLe h j
  have q := mulLt r (nzPos b0)
  rw [mulSwap,mulSwap c] at l
  rw [mulSwap i] at q
  exact down v z b0 (mulDrop (llt l q))

theorem upNot (v : UnitValue M X) (b0 : b ≠ 0) (h : ¬IU851.Below M X a b) :
    Upper M X a b := by
  intro u t _ p
  exact (split_lt _ _).resolve_right fun q => h (weak v p b0 q)

theorem exact_cut (v : UnitValue M X) (w : UnitValue M Y)
    (h : ∀ i j : N M, j ≠ 0 → (IU851.Below M X i j ↔ IU851.Below M Y i j)) : X = Y := by
  have top {V : M.obj} (t : UnitValue M V)
      (s : ∀ i j, i < j → IU851.Below M V i j) : V = M.one := by
    rcases t with rfl|p|r
    · exact (IU851.lower_zero _ _ (s _ _ (next 0))).elim
    · exact p
    obtain ⟨i,j,l,n⟩ := r.2.2.2
    exact (n (s i j l)).elim
  by_cases e : X = M.one
  · exact e.trans (top w (fun i j l => (h i j (Ne.symm (ne_of_lt (llt (zle _) l)))).mp
      (.inl ⟨e,l⟩))).symm
  by_cases r : Y = M.one
  · exact (top v (fun i j l => (h i j (Ne.symm (ne_of_lt (llt (zle _) l)))).mpr
      (.inl ⟨r,l⟩))).trans r.symm
  have aux {U V : M.obj} (t : UnitValue M U) (q : U ≠ M.one) (s : V ≠ M.one)
      (p : ∀ i j : N M, j ≠ 0 → (IU851.Below M U i j ↔ IU851.Below M V i j)) :
      M.sub U V := by
    intro z a
    rcases t with rfl|u|l
    · exact (M.empty_spec _ a).elim
    · exact (q u).elim
    obtain ⟨i,j,rfl,b⟩ := l.1 z a
    exact (((p i j (Ne.symm (ne_of_lt (llt (zle _) b)))).mp
      (.inr ⟨q,a⟩)).resolve_left (fun u => s u.1)).2
  exact M.ext _ _ fun z => ⟨aux v e r h z,aux w r e (fun i j t => (h i j t).symm) z⟩

theorem no_lower (v : UnitValue M X) (n : ¬IU851.Below M X 0 b) (p : b ≠ 0) :
    X = M.empty := by
  apply Classical.byContradiction
  intro e
  obtain ⟨a,d,u,l⟩ := below_pos v e
  exact n (down v u p (by rw [zmul]; exact mulPos l (nzPos p)))

theorem grid (v : UnitValue M X) (d0 : d ≠ 0) :
    ∃ k : N M, k ≤ d ∧ Upper M X k d ∧
      ∀ j, j < k → IU851.Below M X j d := by
  obtain ⟨k,p,u⟩ := Machine.least (P:=fun i => ¬IU851.Below M X i d)
    (blD (V.const X) (Num.norm (V.root M)) (Num.const d)).neg
    ⟨d,fun h => ir _ (below_lt v h)⟩
  exact ⟨k,(total _ _).resolve_right (fun l => u _ l (fun h => ir _ (below_lt v h))),
    upNot v d0 p,fun j t => not_not.mp (u j t)⟩

theorem add_low (v : UnitValue M X) (w : UnitValue M Y) (p : Adds M X Y T)
    (u : IU851.Below M X a d) (z : IU851.Below M Y b d) :
    IU851.Below M T (a ⊞ b) d := by
  rcases p with ⟨rfl,_⟩|⟨rfl,_⟩|⟨_,_,p⟩
  · exact (IU851.lower_zero _ _ u).elim
  · exact (IU851.lower_zero _ _ z).elim
  obtain ⟨i,j,h,l⟩ := rise v u
  have nd := Ne.symm (ne_of_lt (llt (zle _) (below_lt w z)))
  have nj := Ne.symm (ne_of_lt (llt (zle _) (below_lt v h)))
  refine (p _ _ nd).mpr ⟨i,j,b,d,nj,nd,h,z,?_⟩
  change (a ⊞ b) ⊗ (j ⊗ d) < d ⊗ (i ⊗ d ⊞ b ⊗ j)
  rw [←mulA,mulC d,Pmul]
  apply mulLt _ (nzPos nd)
  rw [comm _ (b ⊗ j),comm (i ⊗ d)]
  exact strictR _ l

theorem cancel_side (v : UnitValue M X) (w : UnitValue M Y) (u : UnitValue M Z)
    (p : Adds M X Y T) (q : Adds M X Z T) (nb : b ≠ 0)
    (h : IU851.Below M Y a b) : IU851.Below M Z a b := by
  by_cases x : X = M.empty
  · have e {V} (s : Adds M X V T) : T = V := by
      rcases s with r|⟨rfl,g⟩|r
      · exact r.2
      · exact g.trans x
      · exact (r.1 x).elim
    rwa [←e q,e p]
  apply Classical.byContradiction; intro z
  obtain ⟨i,j,t,l⟩ := rise w h
  have b0 := nzPos nb
  have j0 := llt (zle _) (below_lt w t)
  have d0 := mulPos b0 j0
  have nd := Ne.symm (ne_of_lt d0)
  obtain ⟨k,_,r,g⟩ := grid v nd
  rcases casesN k with rfl|⟨k,rfl⟩
  · exact x (no_lower v (fun t => ir _ (r _ _ nd t)) nd)
  have yl : IU851.Below M Y (S (a ⊗ j)) (b ⊗ j) :=
    weak w t nd (by rw [←mulA i]; exact mulLe (Sle.mpr l) _)
  have zu : Upper M Z (a ⊗ j) (b ⊗ j) := by
    intro i m nm s
    rw [←mulA,mulSwap a]
    exact mulLt (upNot u nb z i m nm s) j0
  have bnd := upper_add q d0 r zu
  have m := add_low v w p (g k (next _)) yl
  rw [ps,←sp] at m
  exact ir _ (bnd _ _ nd m)

theorem cancel_right (v : UnitValue M X) (w : UnitValue M Y) (u : UnitValue M Z)
    (p : Adds M X Y T) (q : Adds M X Z T) : Y = Z :=
  exact_cut w u fun _ _ nb => ⟨cancel_side v w u p q nb,cancel_side v u w q p nb⟩
end IU852FO.Sampler
