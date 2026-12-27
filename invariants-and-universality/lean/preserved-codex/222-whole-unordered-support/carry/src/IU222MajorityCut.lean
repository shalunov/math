import IU222LeastForecast
open IU16410 IU823FO IU821FO IU221FO Classical
noncomputable section
namespace IU222FO.Decode
open IU222FO.Dyadic IU223FO.Slice IU823FO.Machine IU222FO.CertifiedRecoding
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 5600


variable {P Q R : Real M → Prop} {X Y : Real M → Real M}
variable {b d j u v w : N M} {y : Real M}

theorem ratio_down (h : ratio P Q b d) (l : 0 < v)
    (e : weighted u d ≤ weighted b v) : ratio P Q u v := by
  obtain ⟨m,h⟩ := h
  exact ⟨m,cross_less e l h⟩

theorem wt_two (k : N M) : weighted (S 1) k = plus k k := by
  rw [wt_comm,weighted_s,wt_one]

theorem half_disjoint (ad : AD M) (p : Region M P) (q : Region M Q) (r : Region M R)
    (a : ∀ s, P s → R s) (t : ∀ s, Q s → R s)
    (e : ∀ s, P s → Q s → False) (h : ratio P R 1 (S 1))
    (g : ratio Q R 1 (S 1)) : False := by
  obtain ⟨m,u⟩ := h
  obtain ⟨l,v⟩ := g
  have c := ratio_later p r u l
  have f := ratio_later q r v m
  rw [comm l m] at f
  rw [wt_two,wt_comm,wt_one] at c f
  have z : Region M (fun s => P s ∨ Q s) := fun s => (p s).or (q s)
  have y := ((units_add ad p q z e (fun _ => Iff.rfl)) (plus m l)).2
  have k := ll y (monoS (units_mono z r (fun s g => g.elim (a s) (t s)) _))
  rcases total (units P (plus m l)) (units Q (plus m l)) with o|o
  · exact nlt (ll (monoR _ o) k) c
  exact nlt (ll (monoL _ (.inr o)) k) f

theorem above_half {T : N M → Real M → Prop}
    (h : EventuallyAbove P X Y T u w 1 (S 1) y) :
    ∃ m, ∀ l, m ≤ l → forecast P X Y (T u) w (Cyl y l) 1 (S 1) := by
  obtain ⟨a,b,m,g,t⟩ := h
  rw [wt_comm (S 1)] at g
  exact ⟨m,fun l e => ratio_down (t l e) (ltS.mpr (zle _)) (.inr g)⟩

theorem unique_high (ad : AD M) (p : Region M P) (x : SignalD M X) (t : SignalD M Y)
    (h : EventuallyAbove P X Y (digitTest X) (digitQuery b d j u) w 1 (S 1) y)
    (g : EventuallyAbove P X Y (digitTest X) (digitQuery b d j v) w 1 (S 1) y) : u = v := by
  obtain ⟨m,a⟩ := above_half h
  obtain ⟨l,c⟩ := above_half g
  have e := a _ (leP m l)
  have f := c _ (leQ m l)
  let z := Cyl y (plus m l)
  have s : Region M (Cell P X Y w z) :=
    fun r => cellDef p x t (Num.const _) (Num.const _) r
  have v (q) : Region M (fun r => Cell P X Y w z r ∧ digitTest X q r) :=
    fun r => (s r).and (digitTests x (Num.const _) r)
  apply byContradiction
  intro ne
  apply half_disjoint ad (v _) (v _) s (fun _ => And.left) (fun _ => And.left) _ e f
  rintro _ ⟨_,a⟩ ⟨_,g⟩
  simp only [digitTest,digitQuery,lo_cp,hi_cp,Digit] at a g
  exact ne (a.symm.trans g)

theorem best_high (ad : AD M) (p : Region M P) (x : SignalD M X) (t : SignalD M Y)
    (l : Level d u)
    (h : EventuallyAbove P X Y (digitTest X) (digitQuery b d j u) w 1 (S 1) y) :
    bestWord P X Y b d j w y = u :=
  unique_high ad p x t ((best_spec p x t b d j w y).1.2 _ l _ _ h) h

end IU222FO.Decode
