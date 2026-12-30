import FirstJump.Prescribed.Determinacy
import RR.ModelBudget
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace FirstJump.Prescribed.Internal
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical Computes
set_option maxHeartbeats 3000000
set_option maxRecDepth 5500
variable {o a c : Fn M} {x y b g r : Real M} {n m i j k e t u v w : N M}
variable {P Q : N M → Prop}

open IU8114.Finite
open RR.Internal (Sparse)
variable {W : Real M}

def Matches (b r : Real M) (e : N M) := ∀ i, i < e → Out b e i (bit r i)

def Ready (b : Real M) (w s : N M) :=
  ∀ i, i < lo w → ∃ t, t < s ∧ Verified b t ∧ Row t (lo w) i (bit (sample w) i)

theorem readyPC (h : Computes (bit b) a) (r : Computes (bit b) c) :
    Check (bit b) (fun i => Ready b (a i) (c i)) := by
  apply checkEvery _ h.left
  apply checkSome _ (r.ap ident.left)
  have u := h.ap ident.left.left
  exact (verifiedPC _ ident.right).both (rowPC ident.right u.left ident.left.right
    (samplePC u ident.left.right))

theorem bounded_cert (h : Matches b r e) :
    ∃ s, ∀ i, i < e → ∃ t, t < s ∧ Verified b t ∧ Row t e i (bit r i) := by
  let P := fun n => n ≤ e → ∃ s, ∀ i, i < n → ∃ t, t < s ∧ Verified b t ∧ Row t e i (bit r i)
  suffices P e from this (refl _)
  apply D.ind (r:=P) _ _ _ e
  · let n := Num.norm (V.root M)
    apply D.imp (n.le (Num.const e))
    apply D.exN
    apply D.allN
    let s := Num.norm (V.last (base M))
    let i := Num.norm (V.last (base M).up)
    apply D.imp (i.lt n.up.up)
    apply D.exN
    let t := Num.norm (V.last (base M).up.up)
    exact (t.lt s.up.up).and ((verifiedD b t).and
      (rowD t (Num.const e) i.up (bitD (RV.const r) i.up)))
  · exact fun _ => ⟨0,fun i l => (lt0 _ l).elim⟩
  intro n ih l
  obtain ⟨s,k⟩ := ih (ll (.inr (next _)) l)
  obtain ⟨t,v⟩ := h n (Sle.mp l)
  refine ⟨plus s (S t),fun i hi => ?_⟩
  rcases ltS.mp hi with rfl|a
  · exact ⟨t,tll (next _) (leQ _ _),v⟩
  obtain ⟨u,f,g⟩ := k i a
  exact ⟨u,tll f (leP _ _),g⟩

theorem ready_spec (w : N M) : (∃ s, Ready b w s) ↔ Matches b (sample w) (lo w) := by
  constructor
  · rintro ⟨s,h⟩ i hi
    obtain ⟨t,_,v⟩ := h i hi
    exact ⟨t,v⟩
  exact bounded_cert

def output (b : Real M) (p : N M) :=
  let w := lo (hi p)
  if S (lo p) < lo w ∧ Level (lo w) w ∧ Ready b w (hi (hi p)) then cp 1 w else 0

theorem outputPC (b : Real M) : Computes (bit b) (output b) := by
  let w := ident (o:=bit b) |>.right.left
  apply ((Check.lt ident.left.succ w.left).both ((levelPC w.left w).both
    (readyPC w ident.right.right))).choose ((kon 1).pair w) (kon 0) |>.cong
  intro p
  unfold output
  split <;> rename_i h <;> simp [h]

theorem emitted (h : Enumerates (output b) W) (j w : N M) :
    Mark W j w ↔ S j < lo w ∧ Level (lo w) w ∧ Matches b (sample w) (lo w) := by
  rw [h]
  simp only [output,lo_cp,hi_cp]
  constructor
  · rintro ⟨t,z⟩
    split at z
    · rename_i a
      obtain rfl := (cp_inj z).2
      exact ⟨a.1,a.2.1,(ready_spec _).mp ⟨_,a.2.2⟩⟩
    exact (tagged_ne _ z).elim
  rintro ⟨d,c,u⟩
  obtain ⟨s,k⟩ := (ready_spec _).mpr u
  exact ⟨cp w s,by simp only [lo_cp,hi_cp,ite_eq_left (And.intro d (And.intro c k))]⟩

theorem sparse (h : Enumerates (output b) W) : Sparse W := by
  refine ⟨fun j w e => ((emitted h j w).mp e).1,?_⟩
  intro j w v x y e
  obtain ⟨_,l,a⟩ := (emitted h j w).mp x
  obtain ⟨_,f,d⟩ := (emitted h j v).mp y
  rw [← e] at d f
  have r : Agree (sample w) (sample v) (lo w) := fun i hi =>
    row_unique b _ i _ _ (a i hi) (d i hi)
  exact ((level_iff _ _).mp l).trans ((cyl_eq r).trans ((level_iff _ _).mp f).symm)

theorem partial_test (b : Real M) :
    Computes (bit b) (output b) ∧ ∃ W, Enumerates (output b) W ∧ Budget W :=
  ⟨outputPC b,by
    obtain ⟨W,r⟩ := represents (outputPC b).1
    exact ⟨W,r,(sparse r).budget⟩⟩

theorem matched (a : Enumerates (output b) W) (d : S j < e) (h : Matches b r e) :
    OpenAt W j r := by
  refine ⟨Cyl r e,(emitted a j _).mpr ?_,own _ _⟩
  have l : lo (Cyl r e) = e := lo_tab _ _
  rw [l]
  refine ⟨d,⟨r,rfl⟩,fun i hi => ?_⟩
  rw [← agreeCyl (a:=r) (n:=e) (sample_mem _) i hi]
  exact h i hi

theorem finite_matches (l : TLe b x) (a : MartinLof x r) :
    ∃ N, ∀ e, N ≤ e → ¬ Matches b r e := by
  obtain ⟨h,W,u,g⟩ := partial_test b
  obtain ⟨j,t⟩ := a _ _ (Computes.trans l h) u g
  exact ⟨S (S j),fun _ e q => t (matched u (Sle.mp e) q)⟩

end FirstJump.Prescribed.Internal
