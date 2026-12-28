import IU1772PrefixRecursion
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 6000000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Prefix
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {d l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}
variable {P : InternalForcing M} {G : Set P.Conditions}

variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}

structure Iteration (P : InternalForcing M) (n t e R B₀ V Γ : ZFSet.{u}) : Prop where
  space : Space M
  nm : n ∈ M
  tm : t ∈ M
  em : e ∈ M
  reg : Regular M n
  ord : OrdinalSet e
  rm : R ∈ M
  bm : B₀ ∈ M
  schedule : Book.Scheduled e (books M (raw M P.carrier n t e) t) B₀
  power : Pow M (raw M P.carrier n t e) V
  code : Γ ∈ M
  steps : Governed e V Γ (Step M (raw M P.carrier n t e) V t
    P.orderCode R B₀ (host M t P.carrier))

theorem instantiate (W : Space M) (h : Hyp M D L) (c : Capacity M n t e)
    (m : Fits M e (raw M P.carrier n t e)) (rm : R ∈ M)
    (bm : B₀ ∈ M) (b : Book.Scheduled e (books M (raw M P.carrier n t e) t) B₀) :
    ∃ V Γ, Iteration P n t e R B₀ V Γ := by
  obtain ⟨V,p⟩ := W.power m.1
  have iv := Indexed.power W h (indexed_below W (c.index W) m.1 m.2) p
  obtain ⟨Γ,y,z⟩ := produce W c.upper.tm c.upper.rt.1.1 m.1 p iv c.lower.tm
    P.order_mem rm bm (books_mem W m.1 c.lower.tm) b.1 (host_mem W c.lower.tm P.carrier_mem)
  exact ⟨_,_,W,c.lower.idx.1,c.lower.tm,c.upper.tm,c.lower.reg,c.upper.rt.1.1,rm,bm,b,p,y,z⟩

theorem raw_step (W : Space M) (P : InternalForcing M) (um : U ∈ M)
    (ha : pair a f ∈ prod P.carrier U) (hb : pair b g ∈ prod P.carrier U) :
    StepLe M P.orderCode (pair a f) (pair b g) ↔ pair a b ∈ P.orderCode ∧ g ⊆ f :=
  cmp_iff (W.down P.carrier_mem (pair_mem_prod.mp ha).1) (W.down um (pair_mem_prod.mp ha).2)
    (W.down P.carrier_mem (pair_mem_prod.mp hb).1) (W.down um (pair_mem_prod.mp hb).2)

def ordered (W : Space M) (P : InternalForcing M) (um : U ∈ M)
    (cm : C ∈ M) (sub : C ⊆ prod P.carrier U) : InternalForcing M := by
  refine internal W cm (StepLe M P.orderCode) (order_mem W cm P.order_mem) ?_ ?_
  · intro x hx
    obtain ⟨a,ha,f,_,rfl⟩ := mem_prod.mp (sub hx)
    exact (raw_step W P um (sub hx) (sub hx)).mpr ⟨P.refl ⟨a,ha⟩,fun _ h => h⟩
  · intro x hx y hy z hz u v
    obtain ⟨a,ha,f,_,rfl⟩ := mem_prod.mp (sub hx)
    obtain ⟨b,hb,g,_,rfl⟩ := mem_prod.mp (sub hy)
    obtain ⟨c,hc,l,_,rfl⟩ := mem_prod.mp (sub hz)
    obtain ⟨p,q⟩ := (raw_step W P um (sub hx) (sub hy)).mp u
    obtain ⟨r,s⟩ := (raw_step W P um (sub hy) (sub hz)).mp v
    exact (raw_step W P um (sub hx) (sub hz)).mpr
      ⟨P.trans (p := ⟨_,ha⟩) (q := ⟨_,hb⟩) (r := ⟨_,hc⟩) p r,fun _ k => q (s k)⟩

variable (d₁ : Iteration P n t e R B₀ V Γ)
include d₁

theorem short_ground : Short M n (entries e t) ∈ M :=
  short_mem d₁.space d₁.nm (d₁.space.prod d₁.em (letters_mem d₁.space d₁.tm))

def stage (im : i ∈ M) : InternalForcing M :=
  ordered d₁.space P (short_ground d₁)
    (current_mem d₁.space (d₁.space.prod P.carrier_mem (short_ground d₁))
      d₁.power.1 (letters_mem d₁.space d₁.tm) im d₁.code)
    (fun _ h => (mem_sep.mp h).1)

theorem bounded {im : i ∈ M} : (stage d₁ im).carrier ⊆ raw M P.carrier n t e :=
  fun _ h => (mem_sep.mp h).1

theorem stage_order {im : i ∈ M} (ha : pair a f ∈ (stage d₁ im).carrier)
    (hb : pair b g ∈ (stage d₁ im).carrier) :
    pair (pair a f) (pair b g) ∈ (stage d₁ im).orderCode ↔ pair a b ∈ P.orderCode ∧ g ⊆ f :=
  rel_pair.trans ((and_iff_right ha).trans ((and_iff_right hb).trans
    (raw_step d₁.space P (short_ground d₁) (bounded d₁ ha) (bounded d₁ hb))))

end MixedBV.Ground.Relative.Native.Signed.Fusion.Prefix
end
