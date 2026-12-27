import IU885ImageNull
namespace InvariantsUniversality.Internal884.Q885.Split
open ZF InvariantsUniversality.Internal884.Bind Transfer
open IU822Internal.Budget
universe u
variable {M : Type u} [lang.Structure M] [ZF M]
set_option maxRecDepth 10000
set_option maxHeartbeats 6000000


variable {c f μ D Q p W R A B C g ρ F S G H X Y x y : M}

def Extracts (Q p W R ρ μ : M) :=
  ∃ H G, PushOn Q W R H ∧ LiftsOn p G H ∧ ContinuousBits G (power ωₘ) ∧ BorelMap G ∧
    ∀ A U y, Complete μ A y → Back G A U → ∃ x, Complete ρ U x ∧ Twice x y

theorem extract (v : FairImage Q p μ R) (s : Scope μ Q p)
    (j : QuotientProjection Q p) (coin : Law c f μ) (ad : AD M)
    (h : RepresentativeLaw Q p W ρ) (w : Ultra Q W) (n : Nonprincipal Q W) :
    Extracts Q p W R ρ μ := by
  obtain ⟨L,g,i⟩ := word_index M
  obtain ⟨C,d⟩ := ledger ρ
  obtain ⟨F,S,r⟩ := series h j n i d
  have b := r.2.2.1
  obtain ⟨G,m,t⟩ := b.graph
  obtain ⟨H,u,l⟩ := j.descend m (fun _ _ _ _ => b.ezero m t)
  have a := (coin_quotient v s j coin ad).1
  exact ⟨H,G,push_criterion w a u (fun _ _ => image_null v s j coin ad h d r m t u l),
    l,b.continuous m t,⟨m,fun _ _ => pull_borel r m t⟩,fun _ _ _ =>
    completion_domination h d r m t coin ad⟩

def Minimal (Q p R μ : M) := Ultra Q R ∧ Nonprincipal Q R ∧
  ∀ V F, Ultra Q V → Nonprincipal Q V → PushOn Q R V F →
    ∃ ρ, RepresentativeLaw Q p V ρ ∧ Extracts Q p V R ρ μ

theorem minimal (v : FairImage Q p μ R) (s : Scope μ Q p)
    (j : QuotientProjection Q p) (coin : Law c f μ) (ad : AD M) : Minimal Q p R μ := by
  obtain ⟨a,b,h⟩ := coin_quotient v s j coin ad
  refine ⟨a,b,fun V F u n k => ?_⟩
  obtain ⟨_,ρ,r⟩ := h.push s a u k
  exact ⟨ρ,r,extract v s j coin ad r u n⟩

def AboveCoin (D Q p R μ : M) :=
  ∀ F W, MapOn F D Q → Ultra Q W → Nonprincipal Q W → MartinImage F Q W →
    ∃ ρ, RepresentativeLaw Q p W ρ ∧ Extracts Q p W R ρ μ

theorem same_model (M : Type u) [lang.Structure M] [ZF M] (ad : AD M) :
    ∃ D Q p R μ c f : M, Degrees D ∧ Classes Q ∧ QuotientProjection Q p ∧
      Scope μ Q p ∧ Law c f μ ∧ FairImage Q p μ R ∧ RepresentativeLaw Q p R μ ∧
      AboveCoin D Q p R μ ∧ Minimal Q p R μ := by
  obtain ⟨c,f,g⟩ := chart_exists M
  obtain ⟨μ,a⟩ := law_exists g
  obtain ⟨_,w,a',b,e,o,D,Q,p,d,q,j,t,h⟩ := internal_borel_commutation_8_8_5 M ad
  have s : Scope μ Q p := ⟨w,a',b,e,o,a.fair ad,t⟩
  obtain ⟨R,v⟩ := fair_image Q p μ
  refine ⟨D,Q,p,R,μ,c,f,d,q,j,s,a,v,(coin_quotient v s j a ad).2.2,?_,minimal v s j a ad⟩
  intro F W m u n i
  obtain ⟨_,_,_,k⟩ := h F m
  obtain ⟨y,_,_,_,_,r⟩ := k W u i
  obtain ⟨ρ,x⟩ := represent_commuting s y (r.to_coin (fun _ => a.null ad))
  exact ⟨ρ,x,extract v s j a ad x u n⟩
