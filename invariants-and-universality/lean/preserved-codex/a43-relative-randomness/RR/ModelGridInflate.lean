import RR.ModelGridFiber
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace RR.Internal.Cubical
universe u
variable {M : Model.{u}}
open Classical Computes Listing Consumer Chart
set_option maxHeartbeats 4500000
set_option maxRecDepth 5500

variable {Γ : Type u} {A : Ctx M Γ} {i j k : Γ → N M}
variable {m n x y z w a b c h d l r s t p q : N M} {P Q : N M → Prop}
variable {F G : N M → N M → Prop} {f g : Fn M}


open Rounding
variable {u₀ v₀ k₀ i₀ : N M}

open Energy
variable {o : Op M} {e : N M} {baseTape : Real M}

open Representation Joint
variable {B R T U X Y : Real M} {p₁ q₁ : Op M}

def pref (h z : N M) := Cyl (sample z) h
def inflate (P : N M → Prop) (h a z : N M) := Level (plus h a) z ∧ P (pref h z)

theorem prefD (h : N M) (v : Num A i) : Num A (fun z => pref h (i z)) :=
  cylD (sampleD v) (Num.const _)

theorem inflateD (p : LocalPred M P) (h a : N M) : LocalPred M (inflate P h a) :=
  fun z => (levelD (Num.const _) z).and (p (prefD h z))

theorem inflate_card (p : LocalPred M P) (c : Card P n) (u : ∀ w, P w → Level h w)
    (a : N M) : Card (inflate P h a) (stretch n a) := by
  let R := fun x => P (Cyl x h)
  have v : Region M R := fun x => p (cylD x (Num.const _))
  have l : Local h R := fun _ _ e => by unfold R; rw [cyl_eq e]; exact id
  have w : slice R h = P := by
    funext z
    apply propext
    exact ⟨fun ⟨x,e,t⟩ => e.symm ▸ t,fun t => ⟨_,(level_iff _ _).mp (u _ t),
      by unfold R; rwa [← (level_iff _ _).mp (u _ t)]⟩⟩
  have y : inflate P h a = slice R (plus h a) := by
    funext z
    exact propext (slice_iff (l.upward (leP _ _)) z).symm
  have d := size_card v (plus h a)
  rw [size_scale v l,show size R h = n by rw [size,w,c.value]] at d
  rwa [y]

def rectangle (P Q : N M → Prop) (x : N M) :=
  ∃ i j, x = cp i j ∧ P i ∧ Q j

theorem product_card (v : LocalPred M Q) (p : Card P (pow a)) (q : Card Q (pow b)) :
    Card (rectangle P Q) (pow (plus a b)) := by
  obtain ⟨f,t⟩ := p
  have d := Listing.Lottery.copies_card v q (pow a)
  change Card _ (times (pow b) (pow a)) at d
  rw [times_pow,pow,← stretch_assoc] at d
  let z := Num.norm (V.root M)
  apply d.map (f:=fun x => cp (val M f (lo x)) (hi x))
    (graph_exists ((Num.val (V.const f) z.lo).cp z.hi))
  · rintro _ _ ⟨i,j,k,_,rfl⟩ ⟨l,r,s,_,rfl⟩ e
    simp only [lo_cp,hi_cp] at e
    obtain ⟨g,rfl⟩ := cp_inj e
    rw [t.1 _ _ k s g]
  intro z
  constructor
  · rintro ⟨i,j,rfl,h,l⟩
    obtain ⟨s,y,rfl⟩ := (t.2 _).mp h
    exact ⟨cp s j,⟨_,_,y,l,rfl⟩,by simp only [lo_cp,hi_cp]⟩
  rintro ⟨_,⟨i,j,h,l,rfl⟩,rfl⟩
  exact ⟨_,_,by simp only [lo_cp,hi_cp],t.has h,l⟩

end RR.Internal.Cubical
