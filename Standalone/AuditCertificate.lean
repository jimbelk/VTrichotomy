import TrichotomyCertificate

/-! Inspect the actual exported statements after importing only the certificate. -/

#check @OtherAudit.six
#check @OtherAudit.tuple
#check @OtherAudit.dichotomy
#check @OtherAudit.tfThin
#check @OtherAudit.orientNoInjection
#check @OtherAudit.plusNoInjection
#check @OtherAudit.crosscapNoInjection
#check @OtherAudit.allInputs
#check @OtherAudit.rawDecides
#check @OtherAudit.germLanguage
#check @OtherAudit.fibres
#check @OtherAudit.obstruction
#check @OtherAudit.decision
#check @OtherAudit.output
#check @OtherAudit.grammarExact
#check @OtherAudit.stabilizerTrap
#check @TrichotomyAudit.rawTrichotomy
#print axioms TrichotomyAudit.actionExact
#print axioms TrichotomyAudit.noExtraRestriction
#print axioms Trichotomy.quasiTreeConverseForV
#print axioms Trichotomy.finite_germKernel_virtuallyFree
#print Trichotomy.subgroup_trichotomy
#print Trichotomy.EmbedsIn
#print Trichotomy.Z2
#print Trichotomy.Lamplighter
#print axioms TrichotomyAudit.continuousTable
#print axioms TrichotomyAudit.outsideT
#print axioms TrichotomyAudit.rawTrichotomy
#print axioms Trichotomy.subgroup_trichotomy
#print axioms TrichotomyAudit.exactV
#print axioms TrichotomyAudit.fgExact
#print axioms TrichotomyAudit.vfExact
#print axioms TrichotomyAudit.actualSubgroup
#print axioms TrichotomyAudit.composition
#print axioms TrichotomyAudit.shiftLaw
#print axioms TrichotomyAudit.primeLamp
#print axioms TrichotomyAudit.ordinaryTrichotomy
#print axioms Trichotomy.exists_pure_power
#print axioms Trichotomy.Pure.forward_limit
#print axioms Trichotomy.Pure.backward_limit
#print axioms Trichotomy.Pure.identityLocus_pow
#print axioms Trichotomy.Pure.sinks_pow
#print axioms Trichotomy.Pure.sources_pow
#print axioms Trichotomy.sink_trapping
#print axioms Trichotomy.uniform_entrance_of_limits
#print axioms Trichotomy.uniform_neutral_region_of_tables
#print axioms Trichotomy.finiteSet_displacement
#print axioms Trichotomy.finiteSet_displacement_length
#print axioms Trichotomy.avoidancePolynomial_eval
#print axioms Trichotomy.avoidanceBound_mono
#print axioms Trichotomy.disjointEndpoint_activeCover
#print axioms Trichotomy.disjointEndpoint_product_neutralFree
#print axioms Trichotomy.exists_pure_neutralFree
#print axioms Trichotomy.normalized_neutralFree_commutators
#print axioms Trichotomy.wandering_cyclic_subgroup_iso
#print axioms Trichotomy.wandering_finite_cyclic_iso
#print axioms Trichotomy.wandering_embedsZ2
#print axioms Trichotomy.exact_endpointKernel
#print axioms Trichotomy.jointKernel_persistence
#print axioms Trichotomy.exists_transitions_large_power_product
#print axioms Trichotomy.exists_minEndpoints
#print axioms Trichotomy.MinEndpoints.sink_separation
#print axioms Trichotomy.MinEndpoints.source_separation
#print axioms Trichotomy.trapping_return
#print axioms Trichotomy.finite_set_criterion
#print axioms Trichotomy.finite_tuple_criterion
#print axioms Trichotomy.characterizations_of_virtual_freeness
#print axioms Trichotomy.torsionFree_virtuallyFree_isFreeGroup
#print axioms Trichotomy.torsionFree_free_or_Z2
#print axioms Trichotomy.torsionFree_wordHyperbolic_subgroup_isFreeGroup
#print axioms Trichotomy.orientable_closed_surface_not_embedsIn_V
#print axioms Trichotomy.nonorientable_closed_surface_not_embedsIn_V
#print axioms Trichotomy.periodic_germ_witness
#print axioms Trichotomy.periodic_trivial_germ_witness
#print axioms Trichotomy.finite_geometric_obstructions
#print axioms Trichotomy.prime_derived_trap
#print axioms Trichotomy.Algorithm.grammar_for_germs
#print axioms Trichotomy.Algorithm.reduced_germ_test
#print axioms Trichotomy.Algorithm.arbitrary_grammar_saturation
#print axioms Trichotomy.Algorithm.Grammar.fibre_iff
#print axioms Trichotomy.Algorithm.Grammar.lists_values
#print axioms Trichotomy.Algorithm.termination
#print axioms Trichotomy.Algorithm.basis_terminates
#print axioms Trichotomy.Algorithm.decideVF_correct
#print axioms Trichotomy.Algorithm.decideHyperbolic_correct
#print axioms Trichotomy.Algorithm.virtuallyFree_correct
#print axioms Trichotomy.Algorithm.wordHyperbolic_correct
#print axioms Trichotomy.Algorithm.solve_correct
#print axioms Trichotomy.Algorithm.solve
#print axioms Trichotomy.Algorithm.findBasis
#print axioms Trichotomy.Algorithm.reducedTest
#print axioms Trichotomy.Algorithm.virtuallyFree
#print axioms Trichotomy.Algorithm.sameRay_iff
#print axioms SimpleGraph.Connected.isRipsHyperbolic_iff_isGromovHyperbolic
#print axioms OtherAudit.actualSubgroup
#print axioms OtherAudit.vfExact
#print axioms OtherAudit.metric
#print axioms OtherAudit.thinExact
#print axioms OtherAudit.plane
#print axioms OtherAudit.lamps
#print axioms OtherAudit.torsion
#print axioms OtherAudit.abelian
#print axioms OtherAudit.localExact
#print axioms OtherAudit.small
#print axioms OtherAudit.six
#print axioms OtherAudit.tuple
#print axioms OtherAudit.tf
#print axioms OtherAudit.dichotomy
#print axioms OtherAudit.tfThin
#print axioms OtherAudit.orientIso
#print axioms OtherAudit.crosscapIso
#print axioms OtherAudit.orientNoInjection
#print axioms OtherAudit.crosscapNoInjection
#print axioms OtherAudit.allInputs
#print axioms OtherAudit.leaves
#print axioms OtherAudit.tableEntry
#print axioms OtherAudit.rawValid
#print axioms OtherAudit.singleMeaning
#print axioms OtherAudit.rawDecides
#print axioms OtherAudit.periodicWitness
#print axioms OtherAudit.readExact
#print axioms OtherAudit.germLanguage
#print axioms OtherAudit.fibres
#print axioms OtherAudit.lengthSign
#print axioms OtherAudit.obstruction
#print axioms OtherAudit.searches
#print axioms OtherAudit.decision
#print axioms OtherAudit.output
#print axioms OtherAudit.decisionCoversAll
#print axioms OtherAudit.anyGenerators
#print axioms OtherAudit.contraction
#print axioms OtherAudit.endpointMeaning
#print axioms OtherAudit.persistence
#print axioms OtherAudit.productOrder
#print axioms OtherAudit.ambientCriterion
#print axioms OtherAudit.plusIso
#print axioms OtherAudit.plusNoInjection
#print axioms OtherAudit.identityRepresentative
#print axioms OtherAudit.algorithmInvariant
#print axioms OtherAudit.fullReindex
#print axioms OtherAudit.entriesProper
#print axioms OtherAudit.standardReduced
#print axioms OtherAudit.distance
#print axioms OtherAudit.allEndpoints
#print axioms OtherAudit.periodicCode
#print axioms OtherAudit.pointwiseTest
#print axioms OtherAudit.stabilizerTrap
#print axioms OtherAudit.allDeepTraps
#print axioms OtherAudit.closedSupportWreath
#print axioms OtherAudit.grammarExact
#print axioms TrichotomyAudit.X
#print axioms TrichotomyAudit.attach
#print axioms TrichotomyAudit.attach_spec
#print axioms TrichotomyAudit.partition
#print axioms TrichotomyAudit.byPrefixes
#print axioms TrichotomyAudit.Config
#print axioms TrichotomyAudit.unpack
#print axioms TrichotomyAudit.imageIso
#print axioms TrichotomyAudit.realize
#print axioms TrichotomyAudit.forget
#print axioms OtherAudit.imageIso
#print axioms OtherAudit.Thin
#print axioms OtherAudit.FreeIndex
#print axioms OtherAudit.NoPlane
#print axioms OtherAudit.NoLamps
#print axioms OtherAudit.TorsionCondition
#print axioms OtherAudit.AbelianCondition
#print axioms OtherAudit.LocalId
#print axioms OtherAudit.Small
#print axioms OtherAudit.NoTorsion
#print axioms OtherAudit.orient
#print axioms OtherAudit.crosscaps
#print axioms OtherAudit.Full
#print axioms OtherAudit.ProperTable
#print axioms OtherAudit.Periodic
#print axioms OtherAudit.readWord
#print axioms OtherAudit.MatrixTest
#print axioms OtherAudit.Trap
#print axioms OtherAudit.orientPlus
#print axioms OtherAudit.invertLetters
