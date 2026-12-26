import IU844QuotIso
import IURawComparisons842
namespace IU844
universe u
variable {M : Type u} [L.Structure M]
attribute [local instance] donorStructure
variable {z o w c b C Y q f g m x y a t d h j n i s v p D X E U F K r A T B V k ρ τ ε : M}
set_option maxRecDepth 6200
set_option maxHeartbeats 3800000


/-- Adapt the second projection of the published §8.4.2 theorem.
The probability used for the first projection is the same τ. -/
theorem clause842 : Clause842.{u} := by
  intro M inst zf w hw ad c hc Y q hq τ ht no ρ hr ε he
  obtain ⟨z,ez⟩ := zf.empty
  have link : Bridge z w := ⟨zf,ez,hw⟩
  obtain ⟨C,f,g,iso⟩ := link.iso hc
  obtain ⟨p,mp,comp⟩ := iso.dec.compose hq.1.1 zf
  have Q : QuotIso w C c Y q f g p := ⟨iso,hq,mp,comp⟩
  obtain ⟨⟨D,bor,law⟩,unit⟩ := hr
  obtain ⟨E,dom,gen⟩ := link.sigma C
  obtain ⟨ν,lv,push⟩ := (iso.encMap zf bor gen).push zf gen.1 law
  have pv : IU842.prob z w (IU842.bor w C) C ν := by
    obtain ⟨t,ct,ut⟩ := unit
    exact link.probability dom lv ⟨t,(push.2 C c t gen.1.1 iso.enc.pre_full).2 ct,ut⟩
  have pt : IU842.prob z w (IU842.allY Y) Y τ := by
    obtain ⟨⟨P,pw,lt⟩,ut⟩ := ht
    exact link.probability (P := IU842.allY Y) pw lt ut
  have result := IU842.printed_internal_raw_comparisons_8_4_2.{u}
  rw [IU842.printed_def] at result
  have both := result M z w link.donor (link.ad ad) C Y p τ iso.power
    (mp.fn (fun _ => Iff.rfl) (fun _ => Iff.rfl)) (Q.onto link) pt
  obtain ⟨K,B,r,s,o,ck,kr,sm,un,os,ne,im,eq⟩ :=
    both.2 τ pt (Q.singular link bor no) ν ε pv (link.real.mp he.1) (link.nonempty.mp he.2)
  obtain ⟨X,px⟩ := zf.preimage iso.enc.1 K
  have xr := (push.2 K X r (lv.2.1.domain kr) px).1 kr
  have fr := lv.2.2.1 _ _ (lv.2.1.domain kr) kr
  refine ⟨X,link.compact iso ck px,⟨r,s,o,xr,?_,?_,os,?_⟩,B,Q.image px ck.1 im,z,eq,ez⟩
  · exact (link.plus fr he.1 (link.real.mpr sm.1)).mpr sm
  · exact (link.unit (link.real.mpr un.1)).mpr un
  · exact fun so => ne (zf.extSub os so)


end IU844
