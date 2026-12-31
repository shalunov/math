import MartinLR.Hyp.Embedding
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace MartinLR.Hyp
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical
set_option maxHeartbeats 3000000
set_option maxRecDepth 5500
variable {s f : Fn M} {x y b g r : Real M} {n m i j k e t u v w : N M}
variable {X Y : Γ → Real M} {I J K : Γ → N M} {F : Γ → Fn M}

open RR.Internal
variable {P : Real M → Real M → Prop}

def PairD (M : Model.{u}) (P : Real M → Real M → Prop) :=
  ∀ {Γ : Type u} {A : Ctx M Γ} {X Y : Γ → Real M},
    RV A X → RV A Y → D A (fun z => P (X z) (Y z))

def Indexed (P : Real M → Real M → Prop) (x : Real M) (e : N M) :=
  ∃ o, IU8114.Finite.Implements x e (bit o) ∧ TLe o x ∧ Well o ∧
    ∃ b, P x b ∧ TLe b (hierarchy o x)

theorem indexedD (d : PairD M P) : SliceD M (Indexed P) := by
  intro Γ A X I x e
  let o := RV.view (V.last A)
  let b := RV.view (V.last A.up)
  apply D.exR
  apply D.and (Program.implementsD x.up e.up o)
  apply D.and (D.TLe o x.up)
  apply D.and (wellD o)
  apply D.exR
  exact (d x.up.up b).and (D.TLe b (hierarchyD o.up x.up.up))

def BoundedBy (P : Real M → Real M → Prop) (K x : Real M) :=
  TLe K x ∧ ∃ b, P x b ∧ TLe b (hierarchy K x) ∧ TLe (jump (jump b)) (hierarchy K x)

theorem boundedD (d : PairD M P) (K : Real M) : Region M (BoundedBy P K) := by
  intro Γ A X x
  apply D.and (D.TLe (RV.const _) x)
  apply D.exR
  let b := RV.view (V.last A)
  let q := hierarchyD (RV.const K) x.up
  exact (d x.up b).and ((D.TLe b q).and (D.TLe (jumpD (jumpD b)) q))

/-- No invariance assumption for the cofinal bound. In particular P
can retain all of the other conditions on the original witness. -/
theorem fixed_order (ad : AD M) (d : PairD M P)
    (c : Cof (fun x => ∃ b, P x b ∧ HYP x b)) :
    ∃ K : Real M, Full K ∧ Cof (BoundedBy P K) := by
  have a : Cof (fun x => ∃ e, Indexed P x e) := by
    intro v
    obtain ⟨x,l,b,p,o,u,h,t⟩ := c v
    obtain ⟨e,r⟩ := IU8114.Finite.compile u
    exact ⟨x,l,e,o,r,u,h,b,p,t⟩
  obtain ⟨s,hs,e,w⟩ := select ad (Indexed P) (indexedD (P:=P) d) a
  let R := fun v => Program.readout (play s v) e
  have h (v) : IU8114.Finite.Implements (play s v) e (bit (R v)) ∧
      TLe (R v) (play s v) ∧ Well (R v) ∧
      ∃ b, P (play s v) b ∧ TLe b (hierarchy (R v) (play s v)) := by
    obtain ⟨o,t,u,g,p⟩ := (w v).2
    unfold R
    rw [Program.readout_exact t]
    exact ⟨t,u,g,p⟩
  have dr : Chart M R := fun v => Program.readoutD (playD hs v) (Num.const _)
  have dt := @treeD _ R dr
  have wf := tree_wf (R:=R) dr (fun v => (h v).2.2.1)
    (output_continuous (R:=R) hs (e:=e) (fun v => (h v).1))
  let K := bound (Tree R)
  refine ⟨K,bound_full (T:=Tree R) dt wf,fun r => ?_⟩
  let v := join r K
  have l := (w v).1
  obtain ⟨_,u,q,b,p,t⟩ := h v
  have m := t.trans (embedding (T:=Tree R) q u dt wf (fun _ z => ⟨v,z⟩))
  have j := two_more (T:=Tree R) dt wf m
  exact ⟨play s v,(join_l _ _).trans l,(join_r _ _).trans l,b,p,
    (le_jump b).trans ((le_jump _).trans j),j⟩

theorem fixed_cone (ad : AD M) (d : PairD M P)
    (inv : ∀ x y, degree x = degree y → ∀ b, P x b → P y b)
    (c : Cof (fun x => ∃ b, P x b ∧ HYP x b)) :
    ∃ K : Real M, Full K ∧ OnCone (BoundedBy P K) := by
  obtain ⟨K,h,v⟩ := fixed_order (P:=P) ad d c
  refine ⟨K,h,cone_of_cofinal ad _ (boundedD (P:=P) d K) ?_ v⟩
  rintro x y e ⟨u,b,p,a,t⟩
  have l := ((degree_eq x y).mp e).1
  have q := hierarchy_mono h.1 l (u.trans l)
  exact ⟨u.trans l,b,inv _ _ e _ p,a.trans q,t.trans q⟩

end MartinLR.Hyp
