#include <Python.h>

int main(int argc, char **argv) {
    if (argc != 4) {
        return 2;
    }

    for (int script = 2; script < argc; ++script) {
        PyConfig config;
        PyConfig_InitIsolatedConfig(&config);
        config.site_import = 0;
        config.write_bytecode = 0;
        PyStatus status = PyConfig_SetBytesString(&config, &config.home, argv[1]);
        if (!PyStatus_Exception(status)) {
            status = Py_InitializeFromConfig(&config);
        }
        PyConfig_Clear(&config);
        if (PyStatus_Exception(status)) {
            Py_ExitStatusException(status);
        }

        int executed = PyRun_SimpleString(argv[script]);
        int finalized = Py_FinalizeEx();
        if (executed != 0 || finalized < 0) {
            return 1;
        }
    }

    return 0;
}
