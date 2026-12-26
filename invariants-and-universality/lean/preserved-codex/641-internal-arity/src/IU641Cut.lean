import IU641Diagonal
open IU16410 IU823FO
noncomputable section
namespace IU641.FO
universe u
open Classical
set_option maxHeartbeats 1800000
set_option maxRecDepth 5500
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}


def HasLocal (M : Model.{u}) (F y : M.obj) (b k l : N M) :=
  ∃ z c, M.mem z (grid M) ∧ Square M y z b ∧ b ≤ c ∧ LocalBound M F z c k l

theorem localize {F x : M.obj} (h : Reduction1 M F) (hx : M.mem x (grid M)) (a K L : N M) :
    ∃ k y b, K < k ∧ M.mem y (grid M) ∧ Square M x y a ∧ a ≤ b ∧ ¬ HasLocal M F y b k L := by
  apply Classical.byContradiction
  intro no
  let p (n : N M) (z : M.obj) := ∃ d, LocalBound M F z d (S (plus K n)) L
  have pd : DefTest M p := by
    intro Δ C i z hi hz
    unfold p
    repeat' first | with_reducible apply localD | fo2
  have dense (n) (y) (hy : M.mem y (grid M)) (t : Square M x y a) (m : N M) :
      ∃ z b, M.mem z (grid M) ∧ Square M y z m ∧ ∀ u, M.mem u (grid M) → Square M z u b → p n u := by
    have ex : HasLocal M F y (plus a m) (S (plus K n)) L :=
      Classical.byContradiction fun e => no ⟨_,y,_,ltS.mpr (leP _ _),hy,t,leP _ _,e⟩
    obtain ⟨z,c,hz,g,_,l⟩ := ex
    refine ⟨z,c,hz,sq_le g (leQ _ _),?_⟩
    intro u _ b
    exact ⟨c,fun v w hv hw f q => l v w hv hw (sq_chain b f) (sq_chain b q)⟩
  obtain ⟨y,hy,_,g⟩ := grid_baire pd hx a dense
  exact impossible_bounds h hy g

def Persistent (M : Model.{u}) (F z : M.obj) (c k j : N M) :=
  ∀ w d, M.mem w (grid M) → Square M z w c → c ≤ d →
    ∃ u v, M.mem u (grid M) ∧ M.mem v (grid M) ∧
      Square M w u d ∧ Square M w v d ∧ TailFrom M k u v ∧
      read M (read M F u) j.v ≠ read M (read M F v) j.v

/-- The last row of a least local tail bound splits in every subcell.
No set of ambient real points is quantified over. -/
theorem next_cut {F x : M.obj} (h : Reduction1 M F) (hx : M.mem x (grid M)) (a K L : N M) :
    ∃ k j z c, K < k ∧ L ≤ j ∧ M.mem z (grid M) ∧ Square M x z a ∧
      a ≤ c ∧ LocalBound M F z c k (S j) ∧ Persistent M F z c k j := by
  obtain ⟨k,y,b,hk,hy,t,ab,no⟩ := localize h hx a K L
  have ex : ∃ l, HasLocal M F y b k l := by
    obtain ⟨z,c,l,hz,g,m,e⟩ := some_bound h hy b k
    exact ⟨l,z,c,hz,g,m,e⟩
  obtain ⟨l,⟨z,c,hz,g,m,e⟩,min⟩ := first_exists (p:=HasLocal M F y b k)
    (by unfold HasLocal Square digit; repeat' first | with_reducible apply localD | fo1) ex
  have low : L < l := by
    rcases total l L with u|u
    · exact (no ⟨z,c,hz,g,m,fun r s hr hs i j f a ha => e r s hr hs i j f a (ll u ha)⟩).elim
    exact u
  rcases casesN l with rfl|⟨j,rfl⟩
  · exact (lt0 _ low).elim
  refine ⟨k,j,z,c,hk,ltS.mp low,hz,sq_chain t (sq_le g ab),ll ab m,e,?_⟩
  intro w d hw u v
  apply Classical.byContradiction
  intro bad
  refine min j (next _) ⟨w,d,hw,sq_chain g (sq_le u m),ll m v,?_⟩
  intro r s hr hs p q f i l
  rcases l with rfl|l
  · exact Classical.byContradiction fun neq => bad ⟨r,s,hr,hs,p,q,f,neq⟩
  exact e _ _ hr hs (sq_chain u (sq_le p v)) (sq_chain u (sq_le q v)) f i (Sle.mpr l)

end IU641.FO
