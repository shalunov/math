import RR.ModelConsumerThreshold
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace RR.Internal.Representation
universe u
variable {M : Model.{u}}
open Classical Computes Listing Consumer Chart
set_option maxHeartbeats 3000000
set_option maxRecDepth 4500

variable {Γ : Type u} {A : Ctx M Γ} {i j : Γ → N M} {x : Γ → Real M}
variable {X r : Real M} {k n m v s w i₀ : N M} {p : Op M} {f g h : Fn M}

def Covered (w : N M) (j : N M) := ∃ i, i < lo w ∧ look w i = j

theorem coveredPC (a : Computes (Null M) f) (b : Computes (Null M) g) :
    Check (Null M) (fun i => Covered (f i) (g i)) := by
  apply checkSome _ a.left
  exact Check.eq ((a.ap ident.left).look ident.right) (b.ap ident.left)

theorem packed (X : Real M) (n : N M) :
    ∃ t, Shows t X ∧ ∀ j, j < n → bit X j = 1 → Covered t j := by
  let f := fun i => if bit X i = 1 then only i else tab 0 (bit X)
  have u : Inside f := graph_exists (Num.cond
    ((bitD (RV.const X) (Num.norm (V.root M))).eq (Num.const 1))
    ((FnV.fixed (onlyPC (M:=M) ident).1).call (Num.norm (V.root M))) (Num.const _))
  obtain ⟨t,a,b⟩ := bundle u (n:=n) (X:=X) (by
    intro i _
    unfold f
    split
    · exact (only_spec _ _).mpr (by assumption)
    intro j l
    rw [lo_tab] at l
    exact (lt0 _ l).elim)
  refine ⟨t,a,fun j l h => ?_⟩
  have d := b j l
  rw [show f j = only j from ite_eq_left h,only] at d
  obtain ⟨i,c,y⟩ := d 0 (by rw [lo_tab]; exact next _)
  rw [look_tab (inside_const j) (show (0:N M)<1 from next 0)] at y
  exact ⟨i,c,y.symm⟩

def short (s n : N M) := ∀ j, j < lo s → look s j < n

def evidence (t y j : N M) :=
  let a := div2 j
  if hi a = 0 then Covered t (lo a)
  else bit (sample y) (lo (lo a)) = hi (lo a)

theorem evidencePC (a : Computes (Null M) f) (b : Computes (Null M) g)
    (c : Computes (Null M) h) :
    Check (Null M) (fun i => evidence (f i) (g i) (h i)) := by
  have d := (compDiv (Null M)).ap c
  exact Finite.selectPC (Check.eq d.right (kon 0)) (coveredPC a d.left)
    (Check.eq (samplePC b d.left.left) d.left.right)

theorem evidence_sound (a : Shows w X) (y j : N M) (t : evidence w y j) :
    bit (data X (sample y)) j = 1 := by
  rcases parity j with ⟨i,rfl|rfl⟩
  · simp only [evidence,div_even,hi_cp,lo_cp,ite_true] at t
    obtain ⟨u,l,e⟩ := t
    rw [data,ev,(join_spec _ _ _).1,← e,a _ l]
  simp only [evidence,div_odd,hi_cp,lo_cp,ite_eq_right nz] at t
  rw [data,ev,(join_spec _ _ _).2,graph_spec]
  exact t

theorem evidence_complete (a : ∀ j, j < n → bit X j = 1 → Covered w j)
    (y : N M) (l : v < n) (t : bit (data X (sample y)) v = 1) :
    evidence w y v := by
  rcases parity v with ⟨i,rfl|rfl⟩
  · rw [data,ev,(join_spec _ _ _).1] at t
    simp only [evidence,div_even,hi_cp,lo_cp,ite_true]
    exact a i (llt (leP _ _) l) t
  rw [data,ev,(join_spec _ _ _).2,graph_spec] at t
  simpa only [evidence,div_odd,hi_cp,lo_cp,ite_eq_right nz] using t

def localRule (p : Op M) (n t i y z : N M) :=
  let a := cp i z
  p.live a ∧ ∀ j, j < lo (p.need a) →
    look (p.need a) j < n ∧ evidence t y (look (p.need a) j)

theorem localPC {u o : Fn M} (p : Op M) (a : Computes (Null M) f)
    (b : Computes (Null M) g) (c : Computes (Null M) h)
    (d : Computes (Null M) u) (e : Computes (Null M) o) :
    Check (Null M) (fun i => localRule p (f i) (g i) (h i) (u i) (o i)) := by
  have y := p.asks.ap (c.pair e)
  apply (p.test.pre (c.pair e)).both
  apply checkEvery _ y.left
  have j := (y.ap ident.left).look ident.right
  exact (Check.lt j (a.ap ident.left)).both (evidencePC (b.ap ident.left) (d.ap ident.left) j)

def Brief (p : Op M) (X : Real M) (i n : N M) (r : Real M) :=
  ∃ z, Fires p (data X r) i z ∧ short (p.need (cp i z)) n

theorem briefD (p : Op M) (X : Real M) (i : N M) (a : Num A j) (b : RV A x) :
    D A (fun z => Brief p X i (j z) (x z)) := by
  apply D.exN
  let z := Num.norm (V.last A)
  have v := (FnV.fixed p.asks.1).call ((Num.const i).cp z)
  apply D.and (firesD p (dataD X b.up) (Num.const i) z)
  apply D.allN
  let t := Num.norm (V.last A.up)
  exact (t.lt v.lo.up).imp ((v.up.look t).lt a.up.up)

theorem brief_transfer (a : Brief p X i₀ m r) (l : m ≤ n) {s : Real M} (g : Agree r s m) :
    Brief p X i₀ n s := by
  obtain ⟨y,⟨u,t⟩,b⟩ := a
  exact ⟨y,⟨u,fun _ d => data_stable _ g (b _ d) (t _ d)⟩,fun _ d => tll (b _ d) l⟩

theorem local_iff (p : Op M) (i y : N M) (a : Shows w X)
    (b : ∀ j, j < n → bit X j = 1 → Covered w j) :
    (∃ z, localRule p n w i y z) ↔ Brief p X i n (sample y) := by
  constructor
  · rintro ⟨z,u,t⟩
    exact ⟨z,⟨u,fun j d => evidence_sound a _ _ (t j d).2⟩,fun j d => (t j d).1⟩
  rintro ⟨z,⟨u,t⟩,v⟩
  exact ⟨z,u,fun j d => ⟨v j d,evidence_complete b _ (v j d) (t _ d)⟩⟩

end RR.Internal.Representation
