import IU885Completion
/-! The internal measure game on an arbitrary set of tapes. Either it escapes
the sequence of bans or its complement has a positive Borel remainder. -/
namespace InvariantsUniversality.Internal884.Q885.Split
open ZF InvariantsUniversality.Internal884.Bind Transfer
open IU822Internal.Budget
universe u
variable {M : Type u} [lang.Structure M] [ZF M]
set_option maxRecDepth 10000
set_option maxHeartbeats 6000000

open IU822Internal.DiagProb IU822Internal.MeasureLimits
open IU822Internal (binary nat app mem sub borelProbability)
variable {P c μ β D Y x : M}

def Large (μ P : M) := ∃ X v, closedCantor X ∧ Sub X P ∧ app μ X v ∧ ¬IU822Internal.zero v

theorem game_piece (ad : AD M) (h : borelProbability μ) (p : cantorSubset P)
    (b : sequenceIn β Y)
    (l : ∀ k a, nat k → app β k a → unitCut a ∧ ¬IU822Internal.zero a)
    (k : ∀ F D, sequenceIn F D →
      (∀ i B a, nat i → app F i B → app β i a → ∃ w, app μ B w ∧ sub w a) →
        ∃ r, r ∈ₘ P ∧ ¬inUnion F r) :
    Large μ P := by
  have z := zf822 M
  have a := ad822 ad
  obtain ⟨s,hs,w⟩ := IU822Internal.ad_solovay z a ∅ₘ h b k p
  obtain ⟨d,hb,hp,g⟩ := IU822Internal.zf_projection z h b l hs w
  obtain ⟨G,X,v,u,f,j,r,t⟩ := IU822Internal.ad_surviving z a h hb hp g
  exact ⟨X,v,f,(IU822Internal.zf_path_selector z w u t).1,j,r⟩

theorem closed_part (ad : AD M) (h : borelProbability μ)
    (u : app μ D x) (v : ¬IU822Internal.zero x) : Large μ D := by
  obtain ⟨β,Y,b,l,k⟩ := IU822Internal.zf_budget (zf822 M) h u v
  exact game_piece ad h (IU822Internal.Maximal.borel_of_value h u).1 b
    (fun _ _ i e => ⟨(l _ _ i e).1,(l _ _ i e).2.1⟩) k

theorem small_budget (h : borelProbability μ) :
    ∃ c v b, (∀ r, r ∈ₘ c ↔ binary r) ∧ app μ c v ∧ unitCut b ∧ ¬IU822Internal.zero b ∧ ¬sub v b := by
  obtain ⟨_,_,_,_,_,⟨C,v,o,i,t,w,zo,one,q,_⟩,_⟩ := h
  let m := Transfer.half M
  obtain ⟨F,Y,r,u⟩ := costs (show 0 < (1 : Amount M) from zero_lt_one)
  obtain ⟨b,l⟩ := read r (0 : Amount M).ok
  obtain ⟨k,n⟩ := u 0 b l
  have eq : (1 * (0 : Amount M).next * (0 : Amount M).next.next) = m.b := by
    rw [one_mul]
    change (1 : Amount M)* (1 : Amount M).next = 1+1
    rw [one_mul,Num.succ_one]
  rw [eq] at k
  have e : i = (1 : Amount M).val := by
    obtain rfl := IU822Internal.zf_zero_unique (zf822 M) zo (Num.is_zero (zf822 M))
    exact IU822Internal.zf_succ_unique (zf822 M) one (0 : Amount M).is_next
  subst i
  refine ⟨C,v,b,t,w,k.1,n,fun s => ?_⟩
  have j : code m ∈ₘ v := (value_agree q _).mpr
    ⟨price_frac (half_lt M),(below_price m 1).mpr (half_lt M)⟩
  exact (lt_irrefl m) ((below_price m m).mp (((value_agree k) _).mp (s _ j)).2)

theorem homogeneous (ad : AD M) (h : borelProbability μ) (p : cantorSubset P) :
    ∃ X v, closedCantor X ∧ app μ X v ∧ ¬IU822Internal.zero v ∧
      (Sub X P ∨ ∀ x, x ∈ₘ X → ¬ x ∈ₘ P) := by
  obtain ⟨C,y,b,_,m,k,n,j⟩ := small_budget h
  obtain ⟨β,Y,u,l,g⟩ := IU822Internal.zf_budget_cut (zf822 M) h k n
  by_cases r : Large μ P
  · obtain ⟨X,v,a,s,q,w⟩ := r
    exact ⟨X,v,a,q,w,.inl s⟩
  by_contra no
  apply r
  refine game_piece ad h p u l ?_
  intro F D e s
  obtain ⟨U,x,_,w,z,t⟩ := g F D e s
  obtain ⟨B,i,_,q,a,v⟩ := IU822Internal.zf_budget_remainder (zf822 M) h m z j t
  obtain ⟨X,o,f,m',d,h'⟩ := closed_part ad h a v
  by_contra miss
  exact no ⟨X,o,f,d,h',.inr fun x hx hp =>
    miss ⟨x,hp,fun p' => ((q x).mp (m' x hx)).2 ((w x).mpr p')⟩⟩

