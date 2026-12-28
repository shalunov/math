import IU1772UniformityChoose
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 6000000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Uniformity
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {d l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}
variable {P : InternalForcing M} {G : Set P.Conditions}

variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}
variable (d₀ : Data M D L V T E J X Y) (hi : i ∈ D) (lbl : Labels L V T E i n t e)
local notation "P₀" => Bank.site (Data.bank d₀) hi
variable (B : GroundZF M)
variable (hn : n ∈ M) (ht : t ∈ M) {Y' : ZFSet.{u}} (hy : Pow M (prod t t) Y')
local notation "Q₀" => firstOrder (Data.space d₀) hn ht hy
local notation "A₀" => together (Data.space d₀) P₀ Q₀

include lbl B in
theorem preparation_names (h : Hyp M D L) (z : CollectionZF M) :
    ∃ Z : Code P₀, ReadsTable P₀ (trimTable M (P₀).carrier n t e) Z ∧
      ∀ K ∈ books M (raw M (A₀).carrier n t e) t,
        ∃ χ ∈ M, L ∈ χ ∧ Regular M χ ∧ Indexed M χ ∧ ∃ U : Code P₀,
          ∀ j ∈ e, ∃ N : Code P₀, ∀ G : Set (P₀).Conditions, Generic P₀ G →
            let Np := extension P₀ G
            let R := Z.get G
            U.get G = sectionH Np χ ∧ Stable Np χ ∧ Indexed Np (sectionH Np χ) ∧
            TrimRead P₀ G n t e R ∧ TrueTrims Np n t e R ∧ HitsClubs M Np n t e R ∧
            N.get G ∈ sectionH Np χ ∧
            Chain M Np n t (sectionH Np χ) R j (N.get G)
              (parameters (e := e) d₀ hi hn ht hy K R) := by
  have W := d₀.space
  obtain ⟨dn,rn,nt,_⟩ := d₀.true_labels hi lbl
  have high : High n n := fun _ l => larger W d₀.dom dn hi hn rn l
  obtain ⟨O,om,o,_⟩ := digits W hn rn.1.1 high dn
  obtain ⟨C,c,lang⟩ := fixed_language W om o
  obtain ⟨Z,read,b⟩ := prepared_rows d₀ hi lbl B h
  refine ⟨Z,read,?_⟩
  intro K k
  have rd : ∀ G : Set (P₀).Conditions, Generic P₀ G → TrimRead P₀ G n t e (Z.get G) :=
    fun _ g => (b _ g).2.2.2.2.1
  obtain ⟨χ,cm,lc,r,ic,U,a⟩ := uniform_height d₀ hi lbl B hn ht hy h z k Z rd
  have tc := r.1.1.1 _ lc _ lbl.2.1
  let H := bundle (fixed (e := e) d₀ hi hn ht hy K)
  have hm : H ∈ M := bundle_mem W (ground_inputs d₀ hi lbl hn ht hy k) (W.down om (o.mem 0))
  refine ⟨χ,cm,lc,r,ic,U,?_⟩
  intro j je
  have jm := W.down (W.down d₀.bound lbl.2.2.1) je
  have ex (G : Set (P₀).Conditions) (g : Generic P₀ G) :
      ∃ F ∈ U.get G, Quality (extension P₀ G) O C n t (U.get G) H (Z.get G) j F := by
    have W' := generic_space B g
    have sub := ground_subset_extension P₀ (B.basic.checkFragment P₀) g
    obtain ⟨rt,_,hits,tr⟩ := stationary d₀ hi lbl g B h (rd _ g)
    have ar := arithmetic d₀ hi lbl g B h rt
    obtain ⟨eq,st,idx,tb,p⟩ := a _ g
    obtain ⟨R,A,d,q⟩ := Elementary.prepare W' ar st tc idx.1 tb p
    obtain ⟨F,_,fu,u⟩ := Stations.build W' ar st tc idx d hits tr je (Z.mem G) (sub jm)
    obtain ⟨s,v⟩ := (contains d₀ hi hn ht hy K _).mp q
    rw [eq]
    exact ⟨F,fu,qualifies W' o (sub om) (lang _ W' sub) idx.1 u d s v⟩
  obtain ⟨N,y⟩ := choose_chain B h (site_index d₀ hi h) om o c hn ht hm jm ic r.1.1
    U Z (fun _ g => (a _ g).1) ex
  refine ⟨N,?_⟩
  intro G g Np R
  have W' := generic_space B g
  have sub := ground_subset_extension P₀ (B.basic.checkFragment P₀) g
  have u := rd G g
  obtain ⟨rt,_,hits,tr⟩ := stationary d₀ hi lbl g B h u
  obtain ⟨eq,st,idx,_⟩ := a _ g
  have d := y _ g
  rw [eq] at d
  have row : ∀ v ∈ t, pair j v ∈ R → Cof M v n ∧ Cof Np v n :=
    fun _ vt p => ⟨((u.2 j je _ vt).mp p).1,tr j je _ vt p⟩
  exact ⟨eq,st,idx,u,tr,hits,d.1,quality_chain W' o (sub om) (lang _ W' sub) idx.1 rt.1.1
    row (fun _ => contains d₀ hi hn ht hy K R) d.2⟩

end MixedBV.Ground.Relative.Native.Signed.Fusion.Uniformity
end
