import FirstJump.Internal.Shifted.Record
import FirstJump.Internal.Shifted.Fubini
import RR.ModelJointRecovery
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace FirstJump.Internal.Shifted
open Classical RR.Internal
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 2300000
set_option maxRecDepth 4800
variable {Γ : Type u} {A : Ctx M Γ} {x y z : Γ → Real M} {i j k : Γ → N M}

variable {F : Real M → M.obj} {b x₀ y₀ s : Real M}

theorem aeD {P : Γ → Real M → Prop}
    (d : D A.up.up.up (fun z => P z.1.1.1 (view M z.2))) :
    D A (fun z => AE (P z)) := by
  apply D.allN
  apply D.exR
  let k := (Num.norm (V.last A)).up
  let B := RV.view (V.last A.up)
  apply D.and (boundD B k)
  apply allR
  exact d.neg.imp (openD B.up k.up (RV.view (V.last A.up.up)))

def BiRegion (M : Model.{u}) (P : Real M → Real M → Prop) :=
  ∀ {Γ : Type u} {A : Ctx M Γ} {x y : Γ → Real M}, RV A x → RV A y →
    D A (fun z => P (x z) (y z))

theorem ae_swap (ad : AD M) {P : Real M → Real M → Prop} (d : BiRegion M P)
    (u : AE (fun x => AE (P x))) : AE (fun y => AE (fun x => P x y)) := by
  let H := fun z => ∃ x y, z = join x y ∧ P x y
  have r : Region M H := by
    intro Γ A z t
    apply D.exR
    apply D.exR
    let x := (RV.view (V.last A)).up
    let y := RV.view (V.last A.up)
    exact (Representation.eqD t.up.up (x.join y)).and (d x y)
  have t := fubini_in false ad r (u.mono (fun _ a => a.mono fun _ h => ⟨_,_,rfl,h⟩))
  apply (fubini_out true ad r t).mono
  intro y v
  apply v.mono
  rintro x ⟨a,b,e,w⟩
  obtain ⟨rfl,rfl⟩ := Listing.Lottery.join_inj (show join x y = join a b from e)
  exact w

def Adjoins (F : Real M → M.obj) (x s : Real M) :=
  ∀ v, F x = degree v → F (join x s) = degree (join v s)

def AdjoinsAE (F : Real M → M.obj) (x : Real M) := AE (Adjoins F x)

theorem adjoinsD (f : DegreeMap F) : BiRegion M (Adjoins F) := by
  intro Γ A x s t u
  apply allR
  let v := RV.view (V.last A)
  exact ((f.1.graph t.up).eq (V.degree v)).imp
    ((f.1.graph (t.up.join u.up)).eq (V.degree (v.join u.up)))

theorem adjoinsAED (f : DegreeMap F) : Region M (AdjoinsAE F) := by
  intro Γ A x a
  apply aeD (P:=fun t s => Adjoins F (x t) s)
  exact adjoinsD f a.up.up.up (RV.view (V.last _))

theorem congr_join {x y : Real M} (e : degree x = degree y) (s : Real M) :
    degree (join x s) = degree (join y s) := by
  obtain ⟨l,t⟩ := (degree_eq _ _).mp e
  exact (degree_eq _ _).mpr ⟨join_le (l.trans (join_l _ _)) (join_r _ _),
    join_le (t.trans (join_l _ _)) (join_r _ _)⟩

/-- Authentic A.4.3 recovery on a fixed slice. The output representatives
are local to the slice, and the record and exceptional oracle precede r. -/
theorem fixed_parameter (ad : AD M) (dc : DC M) (f : DegreeMap F)
    (u : ∀ r, Raises F (join b r)) :
    ∃ R X, ∀ r, MartinLof X r → RecordAt F b R r := by
  have c : Field (fun t => (join b t).v) :=
    field_of_def (f:=join b) (fun t => (RV.const b).join t)
  obtain ⟨g,_,E,w,_,h,l,v⟩ := slice_selection ad f (a:=join b) c
  obtain ⟨R,p⟩ := recovery M ad dc g E w h
    (fun _ _ a c e => v _ _ a c (join_congr b e))
  exact ⟨R,record_saturate ad f u w l p⟩

theorem fixed_adjoining (ad : AD M) (dc : DC M) (f : DegreeMap F)
    (u : ∀ r, Raises F (join b r)) : AE (fun r => AdjoinsAE F (join b r)) := by
  obtain ⟨R,X,t⟩ := fixed_parameter ad dc f u
  have l := random_ae X
  have p := fubini_out false ad (Oracle.sectionD X) l
  exact (l.both p).mono fun r h => h.2.mono fun s q _ e =>
    adjoining_record (s:=s) f (t r h.1) (t _ q) e

theorem fair_adjoining (ad : AD M) (dc : DC M) (f : DegreeMap F)
    (u : OnCone (Raises F)) : OnCone (AdjoinsAE F) := by
  obtain ⟨b,z⟩ := u
  apply cone_of_cofinal ad _ (adjoinsAED f)
  · intro x y e h
    apply AE.mono h
    intro s t v l
    rw [← f.2.2 _ _ (congr_join e s)]
    exact t _ ((f.2.2 _ _ e).trans l)
  intro r
  have v := fixed_adjoining (b:=join b r) ad dc f
    (fun _ => z _ ((join_l _ _).trans (join_l _ _)))
  obtain ⟨t,p⟩ := v.exists_mem
  exact ⟨_,(join_r _ _).trans (join_l _ _),p⟩

theorem fair_adjoining_graph (ad : AD M) (dc : DC M) {H : M.obj} (f : MapsDegrees M H)
    (u : OnCone (Raises (pull M H))) : OnCone (AdjoinsAE (pull M H)) :=
  fair_adjoining ad dc (pull_degree f) u

end FirstJump.Internal.Shifted
