import FirstJump.Internal.Shifted.Present
import FirstJump.Internal.Shifted.Simulator
import FirstJump.Internal.Shifted.Density
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace FirstJump.Internal.Shifted
open Classical RR.Internal
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 2300000
set_option maxRecDepth 4800
variable {Γ : Type u} {A : Ctx M Γ} {x y z : Γ → Real M} {i j k : Γ → N M}

open IU8114.Oracle
variable {X Y A₀ B₀ m : Real M} {F : Real M → M.obj}

def level (X : Real M) (a : N M) := LevelOpen X (cp 0 a)

/-- Level n is the paper's level n+1. The two programs depend on the
presentation and the minimum, not on the level. -/
def TwoTests (X Y m : Real M) (i : N M) :=
  ∀ n, level X (lo i) n m ∧ AE (fun t => level X (lo i) n t → level Y (hi i) n t) ∧
    Thin (level Y (hi i) n) (S n)

def Source (F : Real M → M.obj) (x : Real M) :=
  ∀ m r, RandomMinimum x m → F x = degree r → ∃ i, TwoTests r (join x m) m i

theorem program_of_stream {f : Fn M} {V : Real M} (a : Computes (bit X) f)
    (h : Enumerates f V) : ∃ e, ∀ n, level X e n = OpenAt V n := by
  obtain ⟨e,u⟩ := Finite.compile a
  refine ⟨e,fun n => funext fun t => propext ?_⟩
  constructor
  · rintro ⟨z,g,p⟩
    exact ⟨_,(cert_emits u h _ _).mpr ⟨z,g,rfl⟩,p⟩
  rintro ⟨w,l,g⟩
  obtain ⟨z,a,rfl⟩ := (cert_emits u h _ _).mp l
  exact ⟨z,a,g⟩

theorem change_oracle (h : TLe X Y) (a : N M) :
    ∃ e, ∀ n, level Y e n = level X a n := by
  have l := paddedPC X (cp 0 a)
  obtain ⟨V,v⟩ := represents l.1
  obtain ⟨e,u⟩ := program_of_stream (Computes.trans h l) v
  refine ⟨e,fun n => ?_⟩
  rw [u]
  funext t
  rw [covered,level,seen_iff]
  exact propext (exists_congr fun _ => padded_stage v _ _ _)

theorem TwoTests.transport {i : N M} (p : TwoTests X Y m i)
    (a : TLe X A₀) (c : TLe Y B₀) : ∃ k, TwoTests A₀ B₀ m k := by
  obtain ⟨e,l⟩ := change_oracle a (lo i)
  obtain ⟨g,v⟩ := change_oracle c (hi i)
  exact ⟨cp e g,fun n => by rw [lo_cp,hi_cp,l,v];exact p n⟩

theorem from_streams {V W : Real M} {f g : Fn M}
    (a : Computes (bit X) f) (l : Enumerates f V)
    (b : Computes (bit Y) g) (q : Enumerates g W)
    (v : ∀ n, OpenAt V n m) (t : ∀ n k, Thin (fun x => OpenAt V n x ∧ ¬ OpenAt W n x) k)
    (w : Budget W) : ∃ i, TwoTests X Y m i := by
  obtain ⟨i,r⟩ := program_of_stream a l
  obtain ⟨j,s⟩ := program_of_stream b q
  refine ⟨cp i j,fun n => ?_⟩
  rw [lo_cp,hi_cp,r,s]
  refine ⟨v n,fun k => (t n k).sub ?_,?_⟩
  · exact fun _ h => ⟨not_not.mp (fun e => h (fun t => (e t).elim)),fun z => h fun _ => z⟩
  obtain ⟨U,p⟩ := mark_set (fun _ y => Mark W n y)
    (markD (RV.const _) (Num.const _) (Num.norm (IU823FO.V.root M)).hi)
  refine ⟨U,(bound_iff _ _).mpr ?_,fun _ ⟨z,h,u⟩ => ⟨z,(p _ _).mpr h,u⟩⟩
  intro k
  have e : Hit U (S n) k = Hit W n k := by funext v; simp only [Hit,p]
  rw [charge,e];exact w n k

theorem levelDef (a : RV A x) (p : Num A i) (q : Num A j) (t : RV A y) :
    D A (fun z => level (x z) (i z) (j z) (y z)) :=
  FirstJump.Internal.Shifted.levelD a p q t

theorem thin_levelD (a : RV A x) (p : Num A i) (q : Num A j) :
    D A (fun z => Thin (level (x z) (i z) (j z)) (S (j z))) := by
  apply D.exR
  let U := RV.view (V.last A)
  apply D.and (boundD U q.up.s)
  apply allR
  let r := RV.view (V.last A.up)
  exact (levelDef a.up.up p.up.up q.up.up r).imp (openD U.up q.up.up.s r)

theorem ae_levelD (a : RV A x) (b : RV A y) (v : Num A i) (n : Num A j) :
    D A (fun z => AE (fun t => level (x z) (lo (i z)) (j z) t →
      level (y z) (hi (i z)) (j z) t)) := by
  apply aeD (P:=fun z t => level (x z) (lo (i z)) (j z) t →
    level (y z) (hi (i z)) (j z) t)
  let u := RV.view (V.last A.up.up)
  exact (levelDef a.up.up.up v.lo.up.up.up n.up.up.up u).imp
    (levelDef b.up.up.up v.hi.up.up.up n.up.up.up u)

theorem testsD (a : RV A x) (b : RV A y) (c : RV A z) (v : Num A i) :
    D A (fun t => TwoTests (x t) (y t) (z t) (i t)) := by
  unfold TwoTests
  apply D.allN
  let n := Num.norm (V.last A)
  exact (levelDef a.up v.up.lo n c.up).and
    ((ae_levelD a.up b.up v.up n).and (thin_levelD b.up v.up.hi n))

theorem minimumRandomD (a : RV A x) (b : RV A y) :
    D A (fun t => RandomMinimum (x t) (y t)) := by
  apply D.congr (p:=fun t => MartinLof (x t) (y t) ∧
    ∃ U, TLe U (x t) ∧ Minimum (fun r => ¬OpenAt U 0 r) (y t)) _ (fun _ => minimum_iff.symm)
  apply D.and (mlD a b)
  apply D.exR
  let U := RV.view (V.last A)
  apply D.and (D.TLe U a.up)
  exact minimumD (U:=fun z r => ¬OpenAt (view M z.2) 0 r) b.up
    (openD U (Num.const _) b.up).neg (openD U.up (Num.const _) (RV.view (V.last A.up))).neg

theorem sourceD (f : DegreeMap F) : Region M (Source F) := by
  intro Γ A x h
  apply allR
  apply allR
  let m := (RV.view (V.last A)).up
  let r := RV.view (V.last A.up)
  apply D.imp (minimumRandomD h.up.up m)
  apply D.imp ((f.1.graph h.up.up).eq (V.degree r))
  apply D.exN
  exact testsD r.up (h.up.up.join m).up m.up (Num.norm (V.last _))

theorem source_cone (ad : AD M) (f : DegreeMap F) (h : Cofinal (Source F)) :
    OnCone (Source F) := by
  apply cone_of_cofinal ad _ (sourceD f) _ h
  intro x y e a m r t w
  obtain ⟨l,q⟩ := (degree_eq _ _).mp e
  obtain ⟨u,U,g,v⟩ := minimum_iff.mp t
  obtain ⟨i,b⟩ := a m r (minimum_iff.mpr ⟨random_down l u,U,g.trans q,v⟩) ((f.2.2 _ _ e).trans w)
  exact b.transport (TLe.refl _) (join_le (l.trans (join_l _ _)) (join_r _ _))

end FirstJump.Internal.Shifted
