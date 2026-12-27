import YuMachineSyntax

open IU16410 IU823FO IU821FO IU8111 IU8111DC
noncomputable section
namespace IU8114.Transport
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 2600000
set_option maxRecDepth 5200
variable {Γ : Type u} {A : Ctx M Γ} {C : Chart M} {B : Basis C}
variable {P Q : M.obj → Prop} {x y : M.obj → Real M}
variable {i j : Γ → N M} {a : Γ → M.obj}

open Oracle

theorem TapeMap.test (dc : DC M) (u : TapeMap B x) (e : N M) :
    Visible B (fun z => Test (x z) e) := by
  apply everyN dc (R:=fun j z => ∀ n, Paid (x z) e j n)
  · intro Γ A _ _ j a
    apply D.allN
    exact paidD (u.defn a.up) (Num.const _) j.up (Num.norm (V.last A))
  intro j
  apply everyN dc (R:=fun n z => Paid (x z) e j n)
  · exact fun n a => paidD (u.defn a) (Num.const _) (Num.const _) n
  intro n
  apply u.local_test dc (n:=plus (S j) n) (R:=fun r => Paid r e j n)
    (fun t => paidD t (Num.const _) (Num.const _) (Num.const _))
  intro r s h
  simp only [Paid,seen_eq e j n h,imp_self]

theorem TapeMap.seen (dc : DC M) (u : TapeMap B x) (v : TapeMap B y) (e j n : N M) :
    Visible B (fun z => Seen (x z) e j n (y z)) := by
  let b := plus (S j) n
  let R := fun w z => Agree (sample w) (x z) b ∧ Seen (sample w) e j n (y z)
  have d : FamilyD R := fun w a => (agreeD (sampleD w) (u.defn a) (Num.const _)).and
    (finiteD (sampleD w) (Num.const _) (Num.const _) (Num.const _) (v.defn a))
  have g (w) : Visible B (R w) := ((constant dc B (sample w)).agree dc u b).both
    (v.local_test dc (seenR _ _ _ _) (seenL _ _ _ _))
  apply (someN dc d g).congr
  intro z
  constructor
  · intro p
    have h := agreeCyl (sample_mem (Cyl (x z) b))
    exact ⟨_,(fun i q => (h i q).symm),by rwa [← seen_eq e j n h]⟩
  rintro ⟨w,h,p⟩
  rwa [← seen_eq e j n h]

theorem TapeMap.level (dc : DC M) (u : TapeMap B x) (v : TapeMap B y) (e j : N M) :
    Visible B (fun z => LevelOpen (x z) e j (y z)) :=
  (someN dc (R:=fun n z => Seen (x z) e j n (y z))
    (fun n a => finiteD (u.defn a) (Num.const _) (Num.const _) n (v.defn a))
    (u.seen dc v e j)).congr fun _ => seen_iff _ _ _ _

theorem TapeMap.relative (dc : DC M) (u : TapeMap B x) (v : TapeMap B y) :
    Visible B (fun z => MartinLof (x z) (y z)) := by
  apply Visible.congr (P:=fun z => Random (x z) (y z)) _ (fun _ => random_iff _ _)
  apply everyN dc (R:=fun e z => Test (x z) e → ∃ j, ¬LevelOpen (x z) e j (y z))
  · intro Γ A _ _ i a
    apply D.imp (admissibleD (u.defn a) i)
    apply D.exN
    exact (levelD (u.defn a.up) i.up (Num.norm (V.last A)) (v.defn a.up)).neg
  intro e
  apply (u.test dc e).imp
  apply someN dc (R:=fun j z => ¬LevelOpen (x z) e j (y z))
  · exact fun j a => (levelD (u.defn a) (Num.const _) j (v.defn a)).neg
  exact fun j => (u.level dc v e j).neg

theorem on_square {R : Real M → Real M → Prop}
    (d : Visible (sq M) (fun z => R (leftR M z) (rightR M z))) :
    Coded (sq M) (fun p => R p.1 p.2) := by
  apply coded_congr _ d
  rintro ⟨r,s⟩
  simp only [square,left_pair,right_pair]

theorem relative_codes (dc : DC M) :
    HasEvaluation (sq M) (fun p => MartinLof p.1 p.2) ∧
    HasEvaluation (sq M) (fun p => ¬MartinLof p.1 p.2) := by
  have h := on_square (R:=MartinLof) ((left dc).relative dc (right dc))
  exact ⟨(coded_iff_evaluation _ _).mp h,(coded_iff_evaluation _ _).mp (coded_neg _ h)⟩

theorem degree_code (dc : DC M) :
    Coded (sq M) (fun p => degree p.1 = degree p.2) :=
  on_square (R:=fun x y => degree x = degree y) ((left dc).degree dc (right dc))

end IU8114.Transport
